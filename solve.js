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
// Speed comes from three choices. Lines are interned once (a shared map from the
// line's text to a small id), so every comparison inside the search is one
// integer comparison. The search keeps, for each depth d, the furthest old-line
// count on every diagonal in one Int32Array, with no object allocated per step:
// the baseline builds a linked list of path objects for every step. The patch is
// then rebuilt from those snapshots by walking back from the first depth that
// reaches both ends, choosing at each depth the same predecessor the forward
// search chose (the deletion when it reaches at least as far).

/** The patch's first word. */
const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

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

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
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
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...editRuns(a.slice(prefix, n - suffix), b.slice(prefix, m - suffix), n - prefix - suffix, m - prefix - suffix));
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
      for (; at < c.o; at++) out.push(written('=', lineTexts[a[at]]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', lineTexts[a[c.o + i]]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', lineTexts[b[c.p + i]]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', lineTexts[a[at]]));
  }
  return out.join('');
}
