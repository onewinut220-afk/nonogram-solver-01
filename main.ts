// Nonogram solver — an entry for make.fun bounty nonogram-solver-01-run-20261202.
//
// Written from scratch for this bounty: an exact line solver (forward/backward
// placement DP), constraint propagation to a fixed point, then depth-first
// search branching on the line with the fewest consistent placements.
//
// Determinism: the search is budgeted by counted work (line solves), never by
// the clock, so two runs on one set write the same bytes. A wall-clock guard
// exists only as a last resort against the 60 s harness timeout; the work
// budgets are sized so it never fires on sets of the published shape.
//
// Run: node main.ts, reading /input/<id>/puzzle.txt (or $MAKEFUN_INPUT_DIR)
// and writing /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR). Every
// instance is always answered in the stated format, even when its search
// budget runs out (best-effort grid, unknown cells empty).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

type Status = 'solved' | 'stuck' | 'contradiction' | 'budget';

interface Puzzle {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0]!.trim().split(/\s+/).map(Number);
  const clue = (l: string): number[] =>
    l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  const rows = lines.slice(1, 1 + h).map(clue);
  const cols = lines.slice(1 + h, 1 + h + w).map(clue);
  return { w, h, rows, cols };
}

// Work budgets (counted line solves). Tuned on the practice set and on
// freshly drawn sets: solvable puzzles settle well under the per-puzzle cap
// (practice i005: 73k, i006: 8k); puzzles that miss it do not solve at 4x
// the cap either, so a larger cap only burns wall time. The caps keep a
// whole set near 15 s on this machine, leaving headroom for the grading
// sandbox (60 s wall) to run slower.
// Env overrides exist only for local tuning; the harness runs the defaults.
const PER_PUZZLE_WORK =
  Number(process.env.NONO_PER_PUZZLE_WORK ?? '') || 100000;
const TOTAL_WORK = Number(process.env.NONO_TOTAL_WORK ?? '') || 700000;
// Last-resort wall guard (ms from process start). Sized so the work budgets
// bind first on any set of the published shape.
const WALL_GUARD_MS = Number(process.env.NONO_WALL_GUARD_MS ?? '') || 50000;
// Branching: a line with more consistent placements than this is not used
// as a branch line (its placements are not enumerated).
const PLACEMENT_CAP = 96;
// Branching: only lines with at most this many unknown cells are counted.
const BRANCH_UNKNOWN_MAX = 14;

const START_MS = Date.now();

class Solver {
  p: Puzzle;
  work = 0; // line solves spent, this puzzle and the shared pool
  nodes = 0; // DFS nodes visited
  shared: { work: number };
  budget: number; // this puzzle's work cap, in line solves
  timedOut = false;

  // Scratch, reused by every line solve (calls are sequential).
  private fwd: Uint8Array;
  private bwd: Uint8Array;
  private emptyPref: Int32Array;
  private fillPref: Int32Array;
  private diff: Int32Array;
  private canEmpty: Uint8Array;
  private out: Int8Array;
  private lineBuf: Int8Array;
  private cnt: Int32Array;

  constructor(p: Puzzle, shared: { work: number }, budget: number) {
    this.p = p;
    this.shared = shared;
    this.budget = budget;
    const maxL = Math.max(p.w, p.h);
    const maxK = Math.max(
      ...p.rows.map((c) => c.length),
      ...p.cols.map((c) => c.length),
      1,
    );
    this.fwd = new Uint8Array((maxK + 1) * (maxL + 1));
    this.bwd = new Uint8Array((maxK + 1) * (maxL + 1));
    this.emptyPref = new Int32Array(maxL + 1);
    this.fillPref = new Int32Array(maxL + 1);
    this.diff = new Int32Array(maxL + 1);
    this.canEmpty = new Uint8Array(maxL);
    this.out = new Int8Array(maxL);
    this.lineBuf = new Int8Array(maxL);
    this.cnt = new Int32Array((maxK + 1) * (maxL + 1));
  }

  private overBudget(): boolean {
    if (this.work >= this.budget || this.shared.work >= TOTAL_WORK) return true;
    if ((this.work & 2047) === 0 && Date.now() - START_MS > WALL_GUARD_MS) {
      this.timedOut = true;
      return true;
    }
    return false;
  }

  /**
   * Solve one line exactly: `line` (UNKNOWN/FILLED/EMPTY) against `clue`.
   * Writes the cells every consistent placement agrees on into `out`
   * (UNKNOWN where placements disagree) and returns true, or false when no
   * placement fits the known cells (a contradiction).
   */
  private solveLine(line: Int8Array, clue: number[], out: Int8Array): boolean {
    this.work++;
    this.shared.work++;
    const L = line.length;
    const k = clue.length;
    const W = L + 1;
    const { fwd, bwd, emptyPref, fillPref, diff, canEmpty } = this;
    for (let i = 0; i < L; i++) {
      emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
      fillPref[i + 1] = fillPref[i] + (line[i] === FILLED ? 1 : 0);
    }

    // fwd[j*W+i]: blocks 0..j-1 fit in line[0..i).
    for (let i = 0; i <= L; i++) fwd[i] = fillPref[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1]!;
      const base = j * W;
      const prev = (j - 1) * W;
      fwd[base] = 0; // j blocks never fit in zero cells
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && emptyPref[i] - emptyPref[s] === 0) {
          if (j === 1) ok = fwd[s] === 1;
          else
            ok =
              s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W + L] !== 1) return false;

    // bwd[j*W+i]: blocks j..k-1 fit in line[i..L).
    for (let i = 0; i <= L; i++)
      bwd[k * W + i] = fillPref[L] - fillPref[i] === 0 ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j]!;
      const base = j * W;
      const next = (j + 1) * W;
      bwd[base + L] = 0; // blocks j..k-1 never fit in zero cells
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && emptyPref[e] - emptyPref[i] === 0) {
          if (j === k - 1) ok = bwd[k * W + e] === 1;
          else
            ok =
              e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }

    // Which cells can be empty, in some placement.
    canEmpty.fill(0);
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W + c] === 1 && bwd[j * W + c + 1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }
    diff.fill(0);
    for (let j = 0; j < k; j++) {
      const len = clue[j]!;
      for (let s = 0; s + len <= L; s++) {
        if (emptyPref[s + len] - emptyPref[s] !== 0) continue;
        const left =
          j === 0
            ? fwd[s] === 1
            : s >= 1 && line[s - 1] !== FILLED && fwd[j * W + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right =
          j === k - 1
            ? bwd[k * W + e] === 1
            : e < L && line[e] !== FILLED && bwd[(j + 1) * W + e + 1] === 1;
        if (!right) continue;
        diff[s]++;
        diff[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += diff[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }

  /** Copy a row / column of `grid` into a scratch line. */
  private readLine(
    grid: Int8Array,
    isRow: boolean,
    index: number,
  ): Int8Array {
    const { w, h } = this.p;
    const buf = this.lineBuf;
    if (isRow) {
      const off = index * w;
      for (let x = 0; x < w; x++) buf[x] = grid[off + x]!;
    } else {
      for (let y = 0; y < h; y++) buf[y] = grid[y * w + index]!;
    }
    return buf;
  }

  private lineLength(isRow: boolean): number {
    return isRow ? this.p.w : this.p.h;
  }

  /**
   * Propagate to a fixed point. `grid` is changed in place. Lines start
   * dirty as given by the seeds (null = every line); a line is re-solved
   * only after one of its cells changed, so a trial that sets one cell
   * costs a handful of line solves, not a whole pass. Returns the outcome;
   * 'budget' when the work budget (or wall guard) ran out.
   */
  propagate(
    grid: Int8Array,
    seedRows: Uint8Array | null = null,
    seedCols: Uint8Array | null = null,
  ): Status {
    const { w, h, rows, cols } = this.p;
    // Dirty queues (a line is queued when one of its cells changed).
    const rowQ: number[] = [];
    const colQ: number[] = [];
    const rowInQ = new Uint8Array(h);
    const colInQ = new Uint8Array(w);
    for (let y = 0; y < h; y++) {
      if (!seedRows || seedRows[y]) {
        rowInQ[y] = 1;
        rowQ.push(y);
      }
    }
    for (let x = 0; x < w; x++) {
      if (!seedCols || seedCols[x]) {
        colInQ[x] = 1;
        colQ.push(x);
      }
    }
    let qi = 0;
    let qj = 0;
    // Interleave rows and columns: drain one queue, then the other.
    while (qi < rowQ.length || qj < colQ.length) {
      while (qi < rowQ.length) {
        const y = rowQ[qi++]!;
        rowInQ[y] = 0;
        const line = this.readLine(grid, true, y);
        const len = w;
        const out = this.out;
        if (!this.solveLine(line.subarray(0, len), rows[y]!, out)) {
          return 'contradiction';
        }
        for (let x = 0; x < w; x++) {
          const v = out[x]!;
          if (v !== UNKNOWN && v !== grid[y * w + x]) {
            grid[y * w + x] = v;
            if (!colInQ[x]) {
              colInQ[x] = 1;
              colQ.push(x);
            }
          }
        }
        if (this.overBudget()) return 'budget';
      }
      while (qj < colQ.length) {
        const x = colQ[qj++]!;
        colInQ[x] = 0;
        const line = this.readLine(grid, false, x);
        const len = h;
        const out = this.out;
        if (!this.solveLine(line.subarray(0, len), cols[x]!, out)) {
          return 'contradiction';
        }
        for (let y = 0; y < h; y++) {
          const v = out[y]!;
          if (v !== UNKNOWN && v !== grid[y * w + x]) {
            grid[y * w + x] = v;
            if (!rowInQ[y]) {
              rowInQ[y] = 1;
              rowQ.push(y);
            }
          }
        }
        if (this.overBudget()) return 'budget';
      }
    }
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN) return 'stuck';
    }
    return 'solved';
  }

  /**
   * Count the placements of `line` against `clue` exactly, stopping above
   * `cap` (returns cap+1 then). DP counting, O(blocks x length), no
   * enumeration. Placements must respect the known cells.
   */
  private countPlacements(
    line: Int8Array,
    clue: number[],
    cap: number,
  ): number {
    const L = line.length;
    const k = clue.length;
    const W = L + 1;
    const { cnt, emptyPref, fillPref } = this;
    for (let i = 0; i < L; i++) {
      emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
      fillPref[i + 1] = fillPref[i] + (line[i] === FILLED ? 1 : 0);
    }
    const lim = cap + 1;
    // cnt[j*W+i]: ways to place blocks 0..j-1 in line[0..i), capped at lim.
    for (let i = 0; i <= L; i++) cnt[i] = fillPref[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1]!;
      const base = j * W;
      const prev = (j - 1) * W;
      cnt[base] = 0; // j blocks never fit in zero cells
      for (let i = 1; i <= L; i++) {
        let n = line[i - 1] !== FILLED ? cnt[base + i - 1] : 0;
        const s = i - len;
        if (s >= 0 && emptyPref[i] - emptyPref[s] === 0) {
          let pre = 0;
          if (j === 1) pre = cnt[s];
          else if (s >= 1 && line[s - 1] !== FILLED) pre = cnt[prev + s - 1];
          n += pre;
          if (n > lim) n = lim;
        }
        cnt[base + i] = n > lim ? lim : n;
      }
    }
    return cnt[k * W + L];
  }

  /**
   * Enumerate every placement of `line` against `clue` (at most `cap` of
   * them; null when there are more). Each placement is a full line of
   * FILLED/EMPTY. Order is deterministic: block starts ascending.
   */
  private enumeratePlacements(
    line: Int8Array,
    clue: number[],
    cap: number,
  ): Int8Array[] | null {
    const L = line.length;
    const k = clue.length;
    const suffixMin = new Int32Array(k + 1);
    for (let j = k - 1; j >= 0; j--) {
      suffixMin[j] = suffixMin[j + 1]! + clue[j]! + (j + 1 < k ? 1 : 0);
    }
    const out: Int8Array[] = [];
    const cur = new Int8Array(L).fill(EMPTY);
    const rec = (j: number, pos: number): boolean => {
      if (out.length > cap) return false;
      if (j === k) {
        for (let i = pos; i < L; i++) if (line[i] === FILLED) return true;
        out.push(cur.slice());
        return true;
      }
      const len = clue[j]!;
      const last = L - suffixMin[j]!;
      for (let s = pos; s <= last; s++) {
        let ok = true;
        for (let i = pos; i < s; i++) {
          if (line[i] === FILLED) {
            ok = false;
            break;
          }
        }
        if (!ok) break;
        for (let i = s; i < s + len; i++) {
          if (line[i] === EMPTY) {
            ok = false;
            break;
          }
        }
        if (!ok) continue;
        if (s + len < L && line[s + len] === FILLED) continue;
        for (let i = s; i < s + len; i++) cur[i] = FILLED;
        if (!rec(j + 1, s + len + 1)) return false;
        for (let i = s; i < s + len; i++) cur[i] = EMPTY;
      }
      return true;
    };
    rec(0, 0);
    return out.length > cap ? null : out;
  }

  /** Pick the branch line: fewest consistent placements, then fewest unknowns.
   * Only lines with at most BRANCH_UNKNOWN_MAX unknown cells are counted:
   * a line with many unknowns has far too many placements to branch on,
   * and counting them all would cost more than the branch is worth. */
  private pickBranch(
    grid: Int8Array,
  ): { isRow: boolean; index: number; placements: Int8Array[] } | null {
    const { w, h, rows, cols } = this.p;
    let best: { isRow: boolean; index: number; count: number } | null = null;
    let bestUnknown = Infinity;
    const consider = (
      isRow: boolean,
      index: number,
      unknown: number,
    ): void => {
      if (unknown > BRANCH_UNKNOWN_MAX) return;
      const line = this.readLine(grid, isRow, index);
      const len = this.lineLength(isRow);
      const clue = isRow ? rows[index]! : cols[index]!;
      const cap = best ? best.count - 1 : PLACEMENT_CAP;
      const n = this.countPlacements(line.subarray(0, len), clue, cap);
      if (n <= 1) return; // a forced line: propagation would have settled it
      if (
        !best ||
        n < best.count ||
        (n === best.count && unknown < bestUnknown)
      ) {
        best = { isRow, index, count: n };
        bestUnknown = unknown;
      }
    };
    // Rows first, then columns, in index order: deterministic.
    for (let y = 0; y < h; y++) {
      let unknown = 0;
      for (let x = 0; x < w; x++) if (grid[y * w + x] === UNKNOWN) unknown++;
      if (unknown > 0) consider(true, y, unknown);
    }
    for (let x = 0; x < w; x++) {
      let unknown = 0;
      for (let y = 0; y < h; y++) if (grid[y * w + x] === UNKNOWN) unknown++;
      if (unknown > 0) consider(false, x, unknown);
    }
    if (!best) return null;
    const line = this.readLine(grid, best.isRow, best.index);
    const len = this.lineLength(best.isRow);
    const clue = best.isRow ? rows[best.index]! : cols[best.index]!;
    const placements = this.enumeratePlacements(
      line.subarray(0, len),
      clue,
      PLACEMENT_CAP,
    );
    if (!placements) return null;
    return { isRow: best.isRow, index: best.index, placements };
  }

  /**
   * Probing on `grid` (changed in place): every unknown cell is tried both
   * ways with a seeded propagation; a value that contradicts is ruled out,
   * and cells both trials agree on are set. Repeats until a full pass moves
   * nothing. Returns the outcome; 'budget' when the work budget ran out.
   */
  private probe(grid: Int8Array): Status {
    const { w, h } = this.p;
    const seedRow = new Uint8Array(h);
    const seedCol = new Uint8Array(w);
    for (let moved = true; moved; ) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        const y = (cell / w) | 0;
        const x = cell % w;
        seedRow.fill(0);
        seedCol.fill(0);
        seedRow[y] = 1;
        seedCol[x] = 1;
        const a = grid.slice();
        a[cell] = FILLED;
        const ra = this.propagate(a, seedRow, seedCol);
        if (ra === 'solved') {
          grid.set(a);
          return 'solved';
        }
        if (ra === 'budget') return 'budget';
        const b = grid.slice();
        b[cell] = EMPTY;
        const rb = this.propagate(b, seedRow, seedCol);
        if (rb === 'solved' && ra === 'contradiction') {
          grid.set(b);
          return 'solved';
        }
        if (rb === 'budget') return 'budget';
        if (ra === 'contradiction' && rb === 'contradiction') {
          return 'contradiction';
        }
        let changed = false;
        if (ra === 'contradiction') {
          grid.set(b);
          changed = true;
        } else if (rb === 'contradiction') {
          grid.set(a);
          changed = true;
        } else {
          const seedR2 = new Uint8Array(h);
          const seedC2 = new Uint8Array(w);
          for (let i = 0; i < grid.length; i++) {
            if (
              grid[i] === UNKNOWN &&
              a[i] !== UNKNOWN &&
              a[i] === b[i]
            ) {
              grid[i] = a[i]!;
              seedR2[(i / w) | 0] = 1;
              seedC2[i % w] = 1;
              changed = true;
            }
          }
          if (changed) {
            const r = this.propagate(grid, seedR2, seedC2);
            if (r === 'solved') return 'solved';
            if (r !== 'stuck') return r;
          }
        }
        if (changed) moved = true;
        if (this.overBudget()) return 'budget';
      }
    }
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN) return 'stuck';
    }
    return 'solved';
  }

  /** Depth-first search for a solution grid, or null when the budget runs out. */
  private search(
    grid: Int8Array,
    seedRows: Uint8Array | null = null,
    seedCols: Uint8Array | null = null,
    depth = 0,
  ): Int8Array | null {
    this.nodes++;
    let status = this.propagate(grid, seedRows, seedCols);
    if (status === 'solved') return grid;
    if (status !== 'stuck') return null; // contradiction or budget
    // Probe at the root and while the unknown core is still small enough
    // for a full pass to be cheap; deeper nodes branch directly.
    let unknowns = 0;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN) unknowns++;
    }
    // Probe at the root and, while the unknown core is small, one level
    // down. A full probe pass costs ~2 trials an unknown cell, so probing
    // every deep node would burn the budget before the tree is explored.
    if (depth === 0 || (depth === 1 && unknowns <= 600)) {
      status = this.probe(grid);
      if (status === 'solved') return grid;
      if (status !== 'stuck') return null;
    }
    const branch = this.pickBranch(grid);
    const { w, h } = this.p;
    if (branch) {
      for (const placement of branch.placements) {
        const g = grid.slice();
        const seedR = new Uint8Array(h);
        const seedC = new Uint8Array(w);
        if (branch.isRow) {
          const off = branch.index * w;
          for (let x = 0; x < w; x++) {
            if (placement[x] !== g[off + x]) {
              g[off + x] = placement[x]!;
              seedC[x] = 1;
            }
          }
          seedR[branch.index] = 1;
        } else {
          for (let y = 0; y < h; y++) {
            if (placement[y] !== g[y * w + branch.index]) {
              g[y * w + branch.index] = placement[y]!;
              seedR[y] = 1;
            }
          }
          seedC[branch.index] = 1;
        }
        const r = this.search(g, seedR, seedC, depth + 1);
        if (r) return r;
        if (this.overBudget()) return null;
      }
      return null;
    }
    // Fallback: no line enumerable under the cap — branch on the first
    // unknown cell of the line with the fewest unknown cells.
    let cell = -1;
    {
      const { w, h } = this.p;
      let bestCount = Infinity;
      for (let y = 0; y < h; y++) {
        let n = 0;
        let first = -1;
        for (let x = 0; x < w; x++) {
          if (grid[y * w + x] === UNKNOWN) {
            n++;
            if (first < 0) first = y * w + x;
          }
        }
        if (n > 0 && n < bestCount) {
          bestCount = n;
          cell = first;
        }
      }
      for (let x = 0; x < w; x++) {
        let n = 0;
        let first = -1;
        for (let y = 0; y < h; y++) {
          if (grid[y * w + x] === UNKNOWN) {
            n++;
            if (first < 0) first = y * w + x;
          }
        }
        if (n > 0 && n < bestCount) {
          bestCount = n;
          cell = first;
        }
      }
    }
    if (cell < 0) return null;
    const seedR = new Uint8Array(h);
    const seedC = new Uint8Array(w);
    seedR[(cell / w) | 0] = 1;
    seedC[cell % w] = 1;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const r = this.search(g, seedR, seedC, depth + 1);
      if (r) return r;
      if (this.overBudget()) return null;
    }
    return null;
  }

  /** Solve the puzzle; always returns a grid (best effort when unsolved). */
  solve(): { grid: Int8Array; solved: boolean; work: number } {
    const grid = new Int8Array(this.p.w * this.p.h);
    const r = this.search(grid);
    if (r) return { grid: r, solved: true, work: this.work };
    // Best effort: propagate a fresh grid under a small fresh allowance so
    // the answer still holds every cell line solving alone can settle.
    const g2 = new Int8Array(this.p.w * this.p.h);
    this.work = 0;
    this.budget = 50000;
    this.propagate(g2);
    return { grid: g2, solved: false, work: this.work };
  }
}

function gridText(p: Puzzle, grid: Int8Array): string {
  const out: string[] = [];
  for (let y = 0; y < p.h; y++) {
    let row = '';
    for (let x = 0; x < p.w; x++) {
      row += grid[y * p.w + x] === FILLED ? '#' : '.';
    }
    out.push(row);
  }
  return out.join('\n') + '\n';
}

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const shared = { work: 0 };
const ids = readdirSync(INPUT_DIR).sort();
const DEBUG = !!process.env.NONO_DEBUG;
for (const id of ids) {
  let puzzle: Puzzle;
  try {
    puzzle = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
  } catch {
    continue;
  }
  const t0 = Date.now();
  const solver = new Solver(puzzle, shared, PER_PUZZLE_WORK);
  const { grid, solved } = solver.solve();
  if (DEBUG) {
    console.error(
      `${id} ${puzzle.w}x${puzzle.h} solved=${solved} work=${solver.work} nodes=${solver.nodes} shared=${shared.work} ms=${Date.now() - t0} timedOut=${solver.timedOut}`,
    );
  }
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridText(puzzle, grid));
}
if (DEBUG) console.error(`total ms=${Date.now() - START_MS} sharedWork=${shared.work}`);
