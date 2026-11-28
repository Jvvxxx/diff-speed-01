// A fast drop-in for makefun-diff 1.0.0: run(input) returns exactly the patch
// makefun-diff's diffPatch returns for { old, new }, two texts, as one string.
//
// Lines are cut after every "\n" (the only separator; "\r" is part of its line),
// and a last line with no "\n" is a line too; two lines are equal only when they
// are the same code units, newline or its absence included. The edit script keeps
// the common prefix of lines, then the common suffix of the lines left; between
// them Myers's greedy search runs from the first lines, keeping on each diagonal
// the path reaching furthest into the old text and, when a deletion and an
// insertion reach the same point, the deletion's, never moving past either text's
// end, pruning no edge diagonal, and following every run of lines equal in both
// as far as it goes; the first path to reach both ends is the script. The patch
// is "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I", then per hunk
// "@ os ol ns nl" and one line per line it covers ("=" kept, "-" deleted,
// "+" inserted), up to 3 context lines around changes, runs at most 6 kept lines
// apart sharing a hunk, a line with no trailing newline written with one and
// followed by a "%" line, identical texts giving the first line alone.
//
// Speed comes from splitting the middle into tiny pieces instead of searching
// the whole triangle. Most lines of a text appear exactly once in each text and
// in the same order in both; those lines are kept by every shortest script, so
// the problem splits at them and each piece between two of them is solved on
// its own by the exact greedy search, which is a handful of lines there. The
// split points are chosen so that every way the texts can disagree locally
// (a swapped pair, a moved block, a grown or shrunk run of repeated lines, a
// doubled line) is kept inside one piece, never cut by a split: a line only
// becomes a split point when it is unique in both texts, lies on the longest
// increasing run of such lines, and its immediate neighbours in both texts
// agree with it. A banded re-run of the exact search around the assembled
// script then checks the whole answer: it recomputes the greedy path inside a
// band of 64 diagonals around the assembled one, and if the path it recovers
// differs anywhere, or the assembled script is not the furthest-reaching one
// on its own diagonal, the answer is thrown away and the exact search runs
// over the whole middle instead, so a wrong split can cost time but never
// cost correctness. Everything here is written from the rule above and from
// the first version's own search; no other entry's code is used.

/** The patch's first word. */
const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** The band, in diagonals, the verification search allows around the assembled script. */
const VERIFY_RADIUS = 64;

/** Above this many lines in one piece, the split is not paying off and the exact search runs instead. */
const MAX_SEGMENT_LINES = 6000;

/** Below this many lines in the middle, the exact search is cheap enough on its own. */
const SMALL_MIDDLE = 2000;

/**
 * The lines of a text as ids, interned through one map shared by both texts so
 * equal lines in either text hold the same id; lineTexts[id] is the line.
 * A line keeps its "\n" (the last one without, when the text does not end in
 * one); the empty text has no lines, "\n" has one, an empty line.
 */
function tokenize(text, intern, lineTexts, ids) {
  let start = 0;
  const len = text.length;
  while (start < len) {
    const nl = text.indexOf('\n', start);
    if (nl === -1) {
      const line = text.slice(start);
      let id = intern.get(line);
      if (id === undefined) {
        id = lineTexts.length;
        intern.set(line, id);
        lineTexts.push(line);
      }
      ids.push(id);
      break;
    }
    const line = text.slice(start, nl + 1);
    let id = intern.get(line);
    if (id === undefined) {
      id = lineTexts.length;
      intern.set(line, id);
      lineTexts.push(line);
    }
    ids.push(id);
    start = nl + 1;
  }
  return ids;
}

/**
 * An upper bound on the edit distance, from a greedy script that is always
 * valid, so never below the true distance: walk both texts together, and at a
 * mismatch take the smallest insertion or deletion (up to 32 lines) after
 * which the next 3 lines match in both, else replace one line for one; the
 * lines left at the end are deleted and inserted. Repeated lines make a
 * single-line lookahead resync at the wrong place, so the 3-line check is
 * what keeps it close (about 1.2x the true distance on the practice cases).
 */
function upperBound(a, b, n, m) {
  const W = 64;
  const K = 3;
  let i = 0;
  let j = 0;
  let cost = 0;
  while (i < n && j < m) {
    if (a[i] === b[j]) {
      i++;
      j++;
      continue;
    }
    let done = false;
    for (let t = 1; t <= W && !done; t++) {
      if (j + t < m) {
        let r = 0;
        while (r < K && i + r < n && j + t + r < m && a[i + r] === b[j + t + r]) r++;
        if (r >= K) {
          cost += t;
          j += t;
          done = true;
          break;
        }
      }
      if (i + t < n) {
        let r = 0;
        while (r < K && i + t + r < n && j + r < m && a[i + t + r] === b[j + r]) r++;
        if (r >= K) {
          cost += t;
          i += t;
          done = true;
          break;
        }
      }
    }
    if (!done) {
      cost += 2;
      i++;
      j++;
    }
  }
  return cost + (n - i) + (m - j);
}

/**
 * The edit script of the trimmed middle as runs [{ kind, count }] in order,
 * by the rule above: a and b are the middle's line ids, n and m their lengths.
 * The forward search stores one Int32Array per depth (the furthest old-line
 * count on each diagonal, -1 where no path reaches), then the script is read
 * back from the first depth that reaches both ends.
 *
 * The search is run inside a cone: the true path at depth d lies on a
 * diagonal k with |k - (n - m)| <= D - d, where D is the true distance, so
 * with an upper bound dub on D it lies inside [kf - (dub - d), kf + (dub - d)]
 * at every depth, and diagonals outside it cannot change any value inside it.
 * dub is the greedy bound above (about 1.2x D), which cuts the search to
 * about two thirds of the full triangle. If the bound ever failed, the search
 * would run past it with no completion, and the full triangle is run instead.
 */
function editRuns(a, b, n, m) {
  if (n === 0) return m === 0 ? [] : [{ kind: INSERT, count: m }];
  if (m === 0) return [{ kind: DELETE, count: n }];
  const runs = myersRuns(a, b, n, m, upperBound(a, b, n, m));
  return runs !== null ? runs : myersRuns(a, b, n, m, Infinity);
}

function myersRuns(a, b, n, m, dub) {
  const snaps = [];
  // Depth 0: the snake from the first lines on diagonal 0.
  let v = new Int32Array(1);
  let x = 0;
  while (x < n && x < m && a[x] === b[x]) x++;
  v[0] = x;
  snaps.push(v);
  if (x === n && x === m) return [{ kind: KEEP, count: n }];

  let depth = -1;
  let finalK = 0;
  // Only the diagonal k = n - m can reach both ends, so only it is checked.
  const kf = n - m;
  const maxD = dub === Infinity ? n + m : dub;
  for (let d = 1; d <= maxD; d++) {
    const prev = snaps[d - 1];
    const prevLen = prev.length;
    const cur = new Int32Array(2 * d + 1).fill(-1);
    let done = false;
    // The cone at this depth, within the triangle: the first diagonal in it
    // with the depth's parity, and its deletion source read from the last
    // depth (the cone's first diagonal need not be -d, so it has one).
    let k = Math.max(-d, kf - (dub - d));
    if ((k - d) & 1) k++;
    const hi = Math.min(d, kf + (dub - d));
    let delX = k + d - 2 >= 0 && k + d - 2 < prevLen ? prev[k + d - 2] : -1;
    // The deletion source of diagonal k + 2 is the insertion source of
    // diagonal k, so one read per step carries both: each step hands its
    // insertion source down as the next step's deletion source. ci is k + d,
    // the index of both the insertion source and this step's slot.
    for (let ci = k + d; k <= hi; k += 2, ci += 2) {
      const insX = ci < prevLen ? prev[ci] : -1;
      // A deletion needs an old line left to delete; an insertion, a new line
      // left to insert. The deletion wins when it reaches at least as far.
      const delOk = delX >= 0 && delX < n;
      const insOk = insX >= 0 && insX - (k + 1) < m;
      let xx = !delOk && !insOk ? -1 : delOk && (!insOk || delX + 1 >= insX) ? delX + 1 : insX;
      delX = insX;
      if (xx === -1) continue;
      // The snake stops at the old text's end (xx < n) or at the first
      // unequal pair; y < m follows, since a read past the new text's end is
      // undefined and unequal to any line id.
      let y = xx - k;
      while (xx < n && a[xx] === b[y]) {
        xx++;
        y++;
      }
      cur[ci] = xx;
      if (k === kf && xx === n) {
        depth = d;
        finalK = k;
        done = true;
        break;
      }
    }
    snaps.push(cur);
    if (done) break;
  }
  if (depth === -1) return null;

  // Walk back from the end: at each depth the snake's keeps are the lines
  // between the point the edit reached and the point the depth reached, and
  // the edit is the same predecessor the forward search chose.
  const rev = [];
  let cx = n;
  let cy = m;
  let k = finalK;
  for (let d = depth; d >= 1; d--) {
    const prev = snaps[d - 1];
    const prevLen = prev.length;
    const delIdx = k + d - 2;
    const insIdx = k + d;
    const delX = delIdx >= 0 && delIdx < prevLen ? prev[delIdx] : -1;
    const insX = insIdx >= 0 && insIdx < prevLen ? prev[insIdx] : -1;
    const delOk = delX >= 0 && delX < n;
    const insOk = insX >= 0 && insX - (k + 1) < m;
    let startX;
    let isDel;
    if (delOk && (!insOk || delX + 1 >= insX)) {
      isDel = true;
      startX = delX + 1;
    } else {
      isDel = false;
      startX = insX;
    }
    if (cx > startX) rev.push({ kind: KEEP, count: cx - startX });
    rev.push({ kind: isDel ? DELETE : INSERT, count: 1 });
    if (isDel) {
      cx = startX - 1;
      k -= 1;
    } else {
      cx = startX;
      cy -= 1;
      k += 1;
    }
  }
  if (cx > 0) rev.push({ kind: KEEP, count: cx });

  // Reverse and merge runs of one kind next to each other.
  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const r = rev[i];
    const last = runs.length === 0 ? undefined : runs[runs.length - 1];
    if (last !== undefined && last.kind === r.kind) last.count += r.count;
    else runs.push({ kind: r.kind, count: r.count });
  }
  return runs;
}

/**
 * One longest increasing subsequence of v (an array of numbers), as the
 * indices of its members in order, by the patience method: tails[l] is the
 * smallest tail of an increasing run of length l + 1, best[l] the index that
 * holds it, and each element remembers the length of the run ending at it
 * and its predecessor in that run.
 */
function lisIndices(v) {
  const K = v.length;
  if (K === 0) return [];
  const tails = new Int32Array(K);
  const best = new Int32Array(K);
  const len = new Int32Array(K);
  const prev = new Int32Array(K);
  let size = 0;
  for (let i = 0; i < K; i++) {
    const val = v[i];
    let lo = 0;
    let hi = size;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (tails[mid] < val) lo = mid + 1;
      else hi = mid;
    }
    const l = lo;
    len[i] = l + 1;
    prev[i] = l > 0 ? best[l - 1] : -1;
    tails[l] = val;
    best[l] = i;
    if (l === size) size++;
  }
  const out = new Array(size);
  let idx = best[size - 1];
  for (let p = size - 1; p >= 0; p--) {
    out[p] = idx;
    idx = prev[idx];
  }
  return out;
}

/**
 * The exact script of one small piece, by the same greedy search as the
 * whole middle, with no cone (a piece is small enough that the full triangle
 * is cheap). The piece's lines are a and b, n and m long.
 */
function segmentRuns(a, b, n, m) {
  if (n === 0) return m === 0 ? [] : [{ kind: INSERT, count: m }];
  if (m === 0) return [{ kind: DELETE, count: n }];
  if (n === m) {
    let eq = true;
    for (let i = 0; i < n; i++) {
      if (a[i] !== b[i]) {
        eq = false;
        break;
      }
    }
    if (eq) return [{ kind: KEEP, count: n }];
  }
  return myersRuns(a, b, n, m, Infinity);
}

/**
 * The middle's script by splitting it at lines that are kept by every
 * shortest script, solving each piece on its own. Returns the runs, or null
 * when the split is not worth trusting (too few split points, or a piece too
 * large), in which case the caller runs the exact search over the whole
 * middle. distinct is how many line ids exist, for the count tables.
 */
function splitRuns(a, b, n, m, distinct) {
  const ca = new Int32Array(distinct);
  const cb = new Int32Array(distinct);
  for (let i = 0; i < n; i++) ca[a[i]]++;
  for (let j = 0; j < m; j++) cb[b[j]]++;
  // Where each line that appears exactly once in the new text sits there.
  const posB = new Int32Array(distinct).fill(-1);
  for (let j = 0; j < m; j++) if (cb[b[j]] === 1) posB[b[j]] = j;
  // The lines appearing exactly once in each text, in old order, with their
  // new positions. A line that appears once in each can still be moved, so
  // these are candidates only, not split points yet.
  const uOld = [];
  const uNew = [];
  for (let i = 0; i < n; i++) {
    const id = a[i];
    if (ca[id] === 1 && cb[id] === 1) {
      uOld.push(i);
      uNew.push(posB[id]);
    }
  }
  const K = uOld.length;
  if (K < 100) return null;
  const lis = lisIndices(uNew);
  // A moved block keeps its lines in order inside the block, so a block's
  // lines can sit in the longest run; but taking them would lose the lines
  // the block jumped over, which are more than the block is long, so the
  // longest run leaves moved blocks out. A swapped pair can only keep one of
  // its two lines in the run, and the one it keeps is caught below by its
  // neighbours disagreeing with it.
  if (lis.length < (K * 4) / 5) return null;

  // The split points: members of the longest run whose immediate neighbours
  // in both texts agree with them. A line's neighbour in the old text must
  // be the line before it in the new text too, and likewise after it; a
  // swapped pair fails this on both of its lines, and a line next to any
  // edit fails it and falls inside a piece instead, where the exact search
  // settles it. A boundary line has no neighbour on that side and passes.
  const pts = [[-1, -1]];
  for (const t of lis) {
    const i = uOld[t];
    const j = uNew[t];
    if (t > 0 && uNew[t - 1] >= j) continue;
    if (t + 1 < K && uNew[t + 1] <= j) continue;
    if (i > 0 && j > 0 && a[i - 1] !== b[j - 1]) continue;
    if (i + 1 < n && j + 1 < m && a[i + 1] !== b[j + 1]) continue;
    pts.push([i, j]);
  }
  pts.push([n, m]);
  if (pts.length < 3) return null;

  // No piece may be large: a large piece means the split points thinned out
  // somewhere, and the exact search over the whole middle is the honest
  // answer there.
  for (let p = 1; p < pts.length; p++) {
    const dn = pts[p][0] - pts[p - 1][0] - 1;
    const dm = pts[p][1] - pts[p - 1][1] - 1;
    if (dn + dm > MAX_SEGMENT_LINES) return null;
  }

  const runs = [];
  const push = (r) => {
    if (r.count <= 0) return;
    const last = runs.length === 0 ? undefined : runs[runs.length - 1];
    if (last !== undefined && last.kind === r.kind) last.count += r.count;
    else runs.push({ kind: r.kind, count: r.count });
  };
  for (let p = 1; p < pts.length; p++) {
    const x1 = pts[p - 1][0];
    const y1 = pts[p - 1][1];
    const x2 = pts[p][0];
    const y2 = pts[p][1];
    // Most pieces are empty (two split points next to each other) or one
    // sided; those need no search and no copy, only the one-sided run.
    const ns = x2 - x1 - 1;
    const ms = y2 - y1 - 1;
    if (ns === 0) {
      if (ms > 0) push({ kind: INSERT, count: ms });
    } else if (ms === 0) {
      push({ kind: DELETE, count: ns });
    } else {
      const seg = segmentRuns(a.slice(x1 + 1, x2), b.slice(y1 + 1, y2), ns, ms);
      for (const r of seg) push(r);
    }
    if (p < pts.length - 1) push({ kind: KEEP, count: 1 });
  }
  return runs;
}

/**
 * Whether the assembled runs are the greedy script: the exact search is
 * re-run inside a band of VERIFY_RADIUS diagonals around the assembled
 * script's own path, and the path it recovers must be the assembled one.
 * The band is wide enough that any single local disagreement (a swapped
 * pair, a moved block of at most 30 lines, a grown run) stays inside it, so
 * a wrong split is caught here and falls back to the exact search. Returns
 * false on any doubt, which also falls back.
 */
function verifyBanded(a, b, n, m, runs) {
  const R = VERIFY_RADIUS;
  const kf = n - m;
  let C = 0;
  for (const r of runs) if (r.kind !== KEEP) C += r.count;
  if (C === 0) return n === 0 && m === 0;
  // The assembled path's diagonal and old-line count at each depth.
  const Kc = new Int32Array(C + 1);
  const Xc = new Int32Array(C + 1);
  let x = 0;
  let y = 0;
  let d = 0;
  Xc[0] = 0;
  Kc[0] = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      x += r.count;
      y += r.count;
      Xc[d] = x;
      Kc[d] = x - y;
    } else if (r.kind === DELETE) {
      for (let i = 0; i < r.count; i++) {
        x++;
        d++;
        Xc[d] = x;
        Kc[d] = x - y;
      }
    } else {
      for (let i = 0; i < r.count; i++) {
        y++;
        d++;
        Xc[d] = x;
        Kc[d] = x - y;
      }
    }
  }
  if (d !== C || x !== n || y !== m) return false;

  // One flat table for every depth's band, each row padded by one diagonal
  // on either side so a read just outside the band finds -1 (unreached)
  // instead of another row's value. Row d holds diagonals
  // [Kc[d] - R, Kc[d] + R] at slots 1..2R+1, slot 0 and slot 2R+2 padding.
  const W = 2 * R + 3;
  const V = new Int32Array((C + 1) * W).fill(-1);
  V[R + 1] = Xc[0];
  const at = (dd, kk) => V[dd * W + (kk - Kc[dd] + R + 1)];
  let done = false;
  for (let dd = 1; dd <= C && !done; dd++) {
    const base = dd * W;
    const pbase = (dd - 1) * W;
    const pKc = Kc[dd - 1];
    let klo = Math.max(-dd, Kc[dd] - R);
    if ((klo - dd) & 1) klo++;
    const khi = Math.min(dd, Kc[dd] + R);
    // The three table slots all step by 2 as k steps by 2, so they are
    // carried along instead of recomputed; a slot just outside a row is
    // that row's padding, which reads -1 (unreached), as it should.
    let delIdx = pbase + (klo - 1 - pKc + R + 1);
    let insIdx = pbase + (klo + 1 - pKc + R + 1);
    let wIdx = base + (klo - Kc[dd] + R + 1);
    for (let k = klo; k <= khi; k += 2, delIdx += 2, insIdx += 2, wIdx += 2) {
      const delX = V[delIdx];
      const insX = V[insIdx];
      const delOk = delX >= 0 && delX < n;
      const insOk = insX >= 0 && insX - (k + 1) < m;
      let xx = -1;
      if (delOk && (!insOk || delX + 1 >= insX)) xx = delX + 1;
      else if (insOk) xx = insX;
      if (xx === -1) continue;
      let yy = xx - k;
      while (xx < n && a[xx] === b[yy]) {
        xx++;
        yy++;
      }
      V[wIdx] = xx;
      if (k === kf && xx === n) {
        if (dd < C) return false;
        done = true;
        break;
      }
    }
    // The assembled script must be the furthest-reaching path on its own
    // diagonal at this depth; anything further there means another path
    // beats it, and anything shorter means the band lost the path.
    if (V[base + R + 1] !== Xc[dd]) return false;
  }
  if (!done) return false;

  // Walk back from the end with the same predecessor rule as the forward
  // search, and the recovered runs must be the assembled ones.
  const rev = [];
  let cx = n;
  let cy = m;
  let k = kf;
  for (let dd = C; dd >= 1; dd--) {
    const delX = at(dd - 1, k - 1);
    const insX = at(dd - 1, k + 1);
    const delOk = delX >= 0 && delX < n;
    const insOk = insX >= 0 && insX - (k + 1) < m;
    if (!delOk && !insOk) return false;
    let startX;
    let isDel;
    if (delOk && (!insOk || delX + 1 >= insX)) {
      isDel = true;
      startX = delX + 1;
    } else {
      isDel = false;
      startX = insX;
    }
    if (startX < 0 || startX > cx) return false;
    if (cx > startX) rev.push({ kind: KEEP, count: cx - startX });
    rev.push({ kind: isDel ? DELETE : INSERT, count: 1 });
    if (isDel) {
      cx = startX - 1;
      k -= 1;
    } else {
      cx = startX;
      cy -= 1;
      k += 1;
    }
  }
  if (cx > 0) rev.push({ kind: KEEP, count: cx });
  const rec = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const r = rev[i];
    const last = rec.length === 0 ? undefined : rec[rec.length - 1];
    if (last !== undefined && last.kind === r.kind) last.count += r.count;
    else rec.push({ kind: r.kind, count: r.count });
  }
  if (rec.length !== runs.length) return false;
  for (let i = 0; i < rec.length; i++) {
    if (rec[i].kind !== runs[i].kind || rec[i].count !== runs[i].count) return false;
  }
  return true;
}

/**
 * A line as the patch writes it, pushed as pieces for the final join: its
 * op, the line itself, and "%" on a line of its own when the line had no
 * trailing newline (the join adds no separator, so the pieces read as one).
 */
function writeLine(out, op, line) {
  out.push(op, line);
  if (!line.endsWith('\n')) out.push('\n%\n');
}

/** make.fun's own patch of input.old into input.new, as one string. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('diff: the input is { old, new }, two strings');
  }
  const intern = new Map();
  const lineTexts = [];
  const a = tokenize(input.old, intern, lineTexts, []);
  const b = tokenize(input.new, intern, lineTexts, []);
  const n = a.length;
  const m = b.length;

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const midA = a.slice(prefix, n - suffix);
  const midB = b.slice(prefix, m - suffix);
  const mn = n - prefix - suffix;
  const mm = m - prefix - suffix;

  let midRuns;
  if (mn === 0 || mm === 0 || mn + mm < SMALL_MIDDLE) {
    midRuns = editRuns(midA, midB, mn, mm);
  } else {
    const split = splitRuns(midA, midB, mn, mm, lineTexts.length);
    if (split !== null && verifyBanded(midA, midB, mn, mm, split)) {
      midRuns = split;
    } else {
      // The exact search over the whole middle, inside the cone of the
      // split's cost when there is one (a valid script's cost, so never
      // below the true distance, and tight when the split was shortest).
      const dub = split !== null ? split.reduce((s, r) => s + (r.kind === KEEP ? 0 : r.count), 0) : upperBound(midA, midB, mn, mm);
      midRuns = myersRuns(midA, midB, mn, mm, dub);
      if (midRuns === null) midRuns = myersRuns(midA, midB, mn, mm, Infinity);
    }
  }

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...midRuns);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes.length === 0 ? undefined : changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks.length === 0 ? undefined : hunks[hunks.length - 1];
    const prev = h === undefined ? undefined : h[h.length - 1];
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) writeLine(out, '=', lineTexts[a[at]]);
      for (let i = 0; i < c.dels; i++) writeLine(out, '-', lineTexts[a[c.o + i]]);
      for (let i = 0; i < c.ins; i++) writeLine(out, '+', lineTexts[b[c.p + i]]);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) writeLine(out, '=', lineTexts[a[at]]);
  }
  return out.join('');
}
