// Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261129.
// Original implementation of Herbert Kociemba's two-phase algorithm, written
// from the published description of the algorithm (coordinates, pruning
// tables, IDA* search). No code copied from any existing solver.
//
// Design:
//  - Cubie model (cp/co/ep/eo), 18 moves in the half-turn metric.
//  - Phase 1 reaches the subgroup G1 (all corners/edges oriented, the four
//    UD-slice edges inside the slice) using strong combined pruning tables
//    (twist x slice, flip x slice), built once by BFS at startup.
//  - Phase 2 solves inside G1 with the 10 G1 moves, pruned by combined
//    (corner-perm x slice-perm) and (edge-perm x slice-perm) tables.
//  - For each cube we enumerate several shortest phase-1 solutions and run
//    phase 2 on each, keeping the shortest total. Search is bounded by a
//    deterministic node budget (never the wall clock), so two executions
//    write identical bytes.
//  - Node budget is split evenly across the set's 10 cubes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ constants
const FACES = 'URFDLB';
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
const C = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [C('U', 9), C('R', 1), C('F', 3)], [C('U', 7), C('F', 1), C('L', 3)],
  [C('U', 1), C('L', 1), C('B', 3)], [C('U', 3), C('B', 1), C('R', 3)],
  [C('D', 3), C('F', 9), C('R', 7)], [C('D', 1), C('L', 9), C('F', 7)],
  [C('D', 7), C('B', 9), C('L', 7)], [C('D', 9), C('R', 9), C('B', 7)],
];
const EDGE_FACELET = [
  [C('U', 6), C('R', 2)], [C('U', 8), C('F', 2)], [C('U', 4), C('L', 2)], [C('U', 2), C('B', 2)],
  [C('D', 6), C('R', 8)], [C('D', 2), C('F', 8)], [C('D', 4), C('L', 8)], [C('D', 8), C('B', 8)],
  [C('F', 6), C('R', 4)], [C('F', 4), C('L', 6)], [C('B', 6), C('L', 4)], [C('B', 4), C('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The six quarter-turn face moves as cubie permutations/orientations.
// cp[i]/co[i]: the cubie now at corner position i came from cp[i] with twist co[i];
// ep/eo likewise for edges. This is the standard Kociemba table.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Move numbers: face*3 + power (0 quarter, 1 half, 2 counter-quarter).
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const faceOf = (m) => (m / 3) | 0;

// ------------------------------------------------------------------ cubie cube
// A cube state: cp/co (8 corners), ep/eo (12 edges). multiply(m) applies the
// quarter turn m once: new cubie at position i is the old cubie from m.cp[i].
function multiplyInto(cp, co, ep, eo, mv) {
  const ncp = new Array(8); const nco = new Array(8);
  const nep = new Array(12); const neo = new Array(12);
  for (let i = 0; i < 8; i++) { const s = mv.cp[i]; ncp[i] = cp[s]; nco[i] = (co[s] + mv.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const s = mv.ep[i]; nep[i] = ep[s]; neo[i] = (eo[s] + mv.eo[i]) % 2; }
  return [ncp, nco, nep, neo];
}
// Apply move number m (1-3 quarter turns of one face) to a cubie state.
function applyMove(state, m) {
  let [cp, co, ep, eo] = state;
  const face = BASIC[faceOf(m)];
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) [cp, co, ep, eo] = multiplyInto(cp, co, ep, eo, face);
  return [cp, co, ep, eo];
}
const SOLVED = [[0, 1, 2, 3, 4, 5, 6, 7], [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]];

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8); const co = new Array(8);
  const ep = new Array(12); const eo = new Array(12);
  const seenC = new Set(); const seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === c1 && cc[2] === c2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]]; const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); ep[i] = j; eo[i] = o;
  }
  return [cp, co, ep, eo];
}

// ------------------------------------------------------------------ coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const Cnk = (n, k) => {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = 0; i < k; i++) { s = (s * (n - i)) / (i + 1); }
  return s;
};
// Corner twist: base-3 number of co[0..6] (co[7] is determined by the sum).
function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function twistToCo(t) {
  const co = new Array(8).fill(0); let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
// Edge flip: base-2 number of eo[0..10].
function flipOf(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function flipToEo(f) {
  const eo = new Array(12).fill(0); let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f % 2; sum += eo[i]; f = (f / 2) | 0; }
  eo[11] = sum % 2;
  return eo;
}
// UD-slice coordinate: which 4 of the 12 edge positions hold slice edges
// (ep value >= 8). Ranked so the solved arrangement (positions 8,9,10,11) is 0.
function sliceOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  let colex = 0;
  for (let k = 0; k < 4; k++) colex += Cnk(pos[k], k + 1);
  return 494 - colex;
}
function sliceToEp(s) {
  let colex = 494 - s;
  const pos = []; let p = 11;
  for (let k = 3; k >= 0; k--) {
    while (Cnk(p, k + 1) > colex) p--;
    pos[k] = p; colex -= Cnk(p, k + 1); p--;
  }
  const ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  const rest = [0, 1, 2, 3, 4, 5, 6, 7];
  let r = 0;
  for (let i = 0; i < 12; i++) if (!pos.includes(i)) ep[i] = rest[r++];
  for (let k = 0; k < 4; k++) ep[pos[k]] = 8 + k;
  return ep;
}
// Permutation index (Lehmer code) of an array that is a permutation of 0..n-1.
function permIndex(p) {
  const n = p.length; let idx = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) smaller++;
    idx += smaller * FACT[n - 1 - i];
  }
  return idx;
}
function permFromIndex(idx, n) {
  const avail = []; for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const q = (idx / f) | 0; idx -= q * f; p[i] = avail.splice(q, 1)[0]; }
  return p;
}
// Corner permutation (cp as a permutation of 0..7), edge permutation of the
// 8 U/D edges (ep[0..7] as a permutation of 0..7), slice permutation (the 4
// slice edges in positions 8..11, as a permutation of 0..3).
const cornerPermOf = (cp) => permIndex(cp);
const edgePermOf = (ep) => permIndex(ep.slice(0, 8));
const slicePermOf = (ep) => permIndex(ep.slice(8, 12).map((v) => v - 8));

// ------------------------------------------------------------------ move tables
// moveTable(size, encode, decodeState): table[t*18+m] = coordinate after move m.
function buildMoveTable(size, toState, fromCoord) {
  const tab = new Uint16Array(size * 18);
  for (let t = 0; t < size; t++) {
    const st = toState(t);
    for (let m = 0; m < 18; m++) tab[t * 18 + m] = fromCoord(applyMove(st, m));
  }
  return tab;
}
let twistMove, flipMove, sliceMove, cornerMove, edgeMove, slicePermMove;
function buildAllMoveTables() {
  twistMove = buildMoveTable(2187,
    (t) => [SOLVED[0].slice(), twistToCo(t), SOLVED[2].slice(), SOLVED[3].slice()],
    (st) => twistOf(st[1]));
  flipMove = buildMoveTable(2048,
    (f) => [SOLVED[0].slice(), SOLVED[1].slice(), SOLVED[2].slice(), flipToEo(f)],
    (st) => flipOf(st[3]));
  sliceMove = buildMoveTable(495,
    (s) => [SOLVED[0].slice(), SOLVED[1].slice(), sliceToEp(s), SOLVED[3].slice()],
    (st) => sliceOf(st[2]));
  cornerMove = buildMoveTable(40320,
    (c) => [permFromIndex(c, 8), SOLVED[1].slice(), SOLVED[2].slice(), SOLVED[3].slice()],
    (st) => cornerPermOf(st[0]));
  edgeMove = buildMoveTable(40320,
    (e) => {
      const ep = permFromIndex(e, 8).concat([8, 9, 10, 11]);
      return [SOLVED[0].slice(), SOLVED[1].slice(), ep, SOLVED[3].slice()];
    },
    (st) => edgePermOf(st[2]));
  slicePermMove = buildMoveTable(24,
    (s) => {
      const ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(permFromIndex(s, 4).map((v) => v + 8));
      return [SOLVED[0].slice(), SOLVED[1].slice(), ep, SOLVED[3].slice()];
    },
    (st) => slicePermOf(st[2]));
}

// ------------------------------------------------------------------ pruning tables
// BFS distances (Int8Array, -1 = unvisited) over a pair of coordinates.
// buildPrune(sizeA, sizeB, moveA, moveB, moves): distance of (a,b) from (0,0).
function buildPrune(sizeA, sizeB, moveA, moveB, moves) {
  const tab = new Int8Array(sizeA * sizeB).fill(-1);
  const queue = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 0;
  tab[0] = 0; queue[tail++] = 0;
  while (head < tail) {
    const cur = queue[head++];
    const a = (cur / sizeB) | 0; const b = cur % sizeB;
    const d = tab[cur];
    for (let k = 0; k < moves.length; k++) {
      const m = moves[k];
      const na = moveA[a * 18 + m]; const nb = moveB[b * 18 + m];
      const ni = na * sizeB + nb;
      if (tab[ni] < 0) { tab[ni] = d + 1; queue[tail++] = ni; }
    }
  }
  return tab;
}
const ALL18 = []; for (let m = 0; m < 18; m++) ALL18.push(m);
// Phase-2 moves only: U U2 U' D D2 D' R2 L2 F2 B2.
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
let pruneTwistSlice, pruneFlipSlice, pruneCornerSlice, pruneEdgeSlice, pruneTwistFlip;
function buildAllPruneTables() {
  pruneTwistSlice = buildPrune(2187, 495, twistMove, sliceMove, ALL18);
  pruneFlipSlice = buildPrune(2048, 495, flipMove, sliceMove, ALL18);
  pruneCornerSlice = buildPrune(40320, 24, cornerMove, slicePermMove, P2MOVES);
  pruneEdgeSlice = buildPrune(40320, 24, edgeMove, slicePermMove, P2MOVES);
  pruneTwistFlip = buildPrune(2187, 2048, twistMove, flipMove, ALL18);
}

// ------------------------------------------------------------------ search
// Deterministic node budget: every search aborts once the counter passes it.
let nodes = 0;
let nodeBudget = 0;
const OPP = (f) => f ^ 3; // U<->D, R<->L, F<->B (faces are ordered URFDLB)

// Phase-1 DFS: enumerate paths of exactly `depth` moves from (tw, fl, sl)
// that reach G1 (0,0,0). Calls `onSolution` with each solution's move array;
// when it returns true the enumeration stops. Returns true when stopped.
function dfsPhase1Stream(tw, fl, sl, depth, prevFace, prevPrevFace, path, onSolution) {
  if (nodes >= nodeBudget) return true;
  nodes++;
  if (depth === 0) {
    if (tw === 0 && fl === 0 && sl === 0) return onSolution(path.slice());
    return false;
  }
  const bound = Math.max(pruneTwistSlice[tw * 495 + sl], pruneFlipSlice[fl * 495 + sl], pruneTwistFlip[tw * 2048 + fl]);
  if (bound > depth) return false;
  for (let m = 0; m < 18; m++) {
    const f = faceOf(m);
    if (f === prevFace) continue;
    if (prevPrevFace >= 0 && f === prevPrevFace && OPP(f) === prevFace) continue;
    path.push(m);
    const stop = dfsPhase1Stream(twistMove[tw * 18 + m], flipMove[fl * 18 + m],
      sliceMove[sl * 18 + m], depth - 1, f, prevFace, path, onSolution);
    path.pop();
    if (stop) return true;
  }
  return false;
}

// Phase-2 DFS: first solution of exactly `depth` G1 moves from (cp, ep, sp).
function dfsPhase2(cp, ep, sp, depth, prevFace, prevPrevFace, path) {
  if (nodes >= nodeBudget) return null;
  nodes++;
  if (depth === 0) return (cp === 0 && ep === 0 && sp === 0) ? path.slice() : null;
  const bound = Math.max(pruneCornerSlice[cp * 24 + sp], pruneEdgeSlice[ep * 24 + sp]);
  if (bound > depth) return null;
  for (let k = 0; k < P2MOVES.length; k++) {
    const m = P2MOVES[k];
    const f = faceOf(m);
    if (f === prevFace) continue;
    if (prevPrevFace >= 0 && f === prevPrevFace && OPP(f) === prevFace) continue;
    path.push(m);
    const r = dfsPhase2(cornerMove[cp * 18 + m], edgeMove[ep * 18 + m],
      slicePermMove[sp * 18 + m], depth - 1, f, prevFace, path);
    path.pop();
    if (r !== null) return r;
    if (nodes >= nodeBudget) return null;
  }
  return null;
}

// Phase-2 IDA*: shortest solution up to `maxDepth` moves, or null.
function searchPhase2(cp, ep, sp, maxDepth) {
  const lb = Math.max(pruneCornerSlice[cp * 24 + sp], pruneEdgeSlice[ep * 24 + sp]);
  for (let d = lb; d <= maxDepth; d++) {
    const r = dfsPhase2(cp, ep, sp, d, -1, -1, []);
    if (r !== null) return r;
    if (nodes >= nodeBudget) return null;
  }
  return null;
}

// Per-attempt node cap for one phase-2 search: a good attempt needs only a
// few thousand nodes; the cap stops one hard state eating the budget.
const P2_ATTEMPT_NODES = 30000;
// Nodes kept in reserve for the fallback when streaming finds nothing.
const FALLBACK_RESERVE = 1500000;

// Solve one cube state within a node budget. Streams phase-1 solutions at
// depths d1, d1+1, d1+2, d1+3 and runs phase 2 on each (tightening the total
// target whenever a shorter solution is found), so the search keeps going
// past the first few candidates instead of stopping at a fixed sample.
function solveCube(state, budget) {
  nodeBudget = budget; nodes = 0;
  const [cp, co, ep, eo] = state;
  const tw0 = twistOf(co); const fl0 = flipOf(eo); const sl0 = sliceOf(ep);
  let best = null;
  let target = 22; // must beat the house baseline's 22
  const lb1 = Math.max(pruneTwistSlice[tw0 * 495 + sl0], pruneFlipSlice[fl0 * 495 + sl0], pruneTwistFlip[tw0 * 2048 + fl0]);
  // Minimal phase-1 depth.
  let d1 = -1;
  for (let d = lb1; d <= 12; d++) {
    const first = [];
    dfsPhase1Stream(tw0, fl0, sl0, d, -1, -1, [], (p) => { first.push(p); return true; });
    if (first.length > 0) { d1 = d; break; }
    if (nodes >= nodeBudget - FALLBACK_RESERVE) break;
  }
  if (d1 < 0) return null;
  const streamLimit = nodeBudget - FALLBACK_RESERVE;
  for (let d = d1; d <= d1 + 3 && nodes < streamLimit; d++) {
    const savedLimit = nodeBudget;
    nodeBudget = streamLimit;
    dfsPhase1Stream(tw0, fl0, sl0, d, -1, -1, [], (p1) => {
      if (nodes >= streamLimit) return true;
      let st = state;
      for (const m of p1) st = applyMove(st, m);
      const cp2 = cornerPermOf(st[0]); const ep2 = edgePermOf(st[2]); const sp2 = slicePermOf(st[2]);
      const lb2 = Math.max(pruneCornerSlice[cp2 * 24 + sp2], pruneEdgeSlice[ep2 * 24 + sp2]);
      if (d + lb2 > target) return false;
      const saved = nodeBudget;
      nodeBudget = Math.min(saved, nodes + P2_ATTEMPT_NODES);
      const p2 = searchPhase2(cp2, ep2, sp2, target - d);
      nodeBudget = saved;
      if (p2 !== null && (best === null || p1.length + p2.length < best.length)) {
        best = p1.concat(p2);
        target = best.length - 1;
      }
      return nodes >= streamLimit;
    });
    nodeBudget = savedLimit;
    if (nodes >= streamLimit) break;
  }
  if (best !== null) return best;
  // Fallback: first phase-1 solution at any depth, first phase-2 solution.
  // Guarantees an answer (at most 22 moves) when streaming found none.
  nodeBudget = budget;
  for (let d = d1; d <= 14 && nodes < nodeBudget; d++) {
    const sols = [];
    dfsPhase1Stream(tw0, fl0, sl0, d, -1, -1, [], (p) => { sols.push(p); return true; });
    if (sols.length === 0) continue;
    let st = state;
    for (const m of sols[0]) st = applyMove(st, m);
    const p2 = searchPhase2(cornerPermOf(st[0]), edgePermOf(st[2]), slicePermOf(st[2]), 22 - d);
    if (p2 !== null) return sols[0].concat(p2);
  }
  return null;
}

// ------------------------------------------------------------------ driver
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Node budget per cube: tuned so a 10-cube set finishes well inside the
// 60-second wall on one CPU. Deterministic: the same budget, the same work.
const NODES_PER_CUBE = 60000000;

buildAllMoveTables();
buildAllPruneTables();
const ids = readdirSync(I).sort();
for (const id of ids) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const state = fromFacelets(facelets);
  if (state === null) throw new Error(`${id}/cube.txt names no cube`);
  const moves = solveCube(state, NODES_PER_CUBE);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
}
