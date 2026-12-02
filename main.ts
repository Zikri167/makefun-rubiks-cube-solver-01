// Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261129.
// Original implementation of Herbert Kociemba's two-phase algorithm, written
// from the published description of the algorithm (coordinates, pruning
// tables, IDA* search). No code copied from any existing solver.
//
// Design:
//  - Cubie model (cp/co/ep/eo), 18 moves in the half-turn metric.
//  - Phase 1 reaches the subgroup G1 (all corners/edges oriented, the four
//    UD-slice edges inside the slice) using combined pruning tables
//    (twist x slice, flip x slice, twist x flip), built once by BFS at startup.
//  - Phase 2 solves inside G1 with the 10 G1 moves, pruned by combined
//    (corner-perm x slice-perm) and (edge-perm x slice-perm) tables, with
//    cheap corner/edge distance prefilters on each phase-1 candidate.
//  - Each cube is solved in three views: as given, and conjugated by a
//    quarter turn about the x axis and about the z axis. Each view is a
//    different two-phase decomposition; solution moves map back by the
//    inverse face permutation, and the shortest total wins.
//  - Stage A enumerates phase-1 depths up to 12 per view (exhaustive near
//    the minimum, work-capped deeper). Stage B streams depth-13 phase-1
//    solutions from one shared deterministic work pool: identity streams
//    first receive a base slice, then all streams share the pool in slices
//    weighted by measured candidate density. A stream stops at its first
//    depth-13 improvement; a cube stops at 17 moves.
//  - All budgets count expanding search nodes, never the wall clock, so two
//    executions write identical bytes.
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
// Fast permutation index (bitmask Lehmer code) for permutations of 0..n-1, n<=8.
const POP8 = new Uint8Array(256);
for (let i = 1; i < 256; i++) POP8[i] = POP8[i >> 1] + (i & 1);
function permIndexFast(p, n) {
  let idx = 0; let mask = 0;
  for (let i = 0; i < n; i++) {
    const v = p[i];
    idx += (v - POP8[mask & ((1 << v) - 1)]) * FACT[n - 1 - i];
    mask |= 1 << v;
  }
  return idx;
}
// O(n^2) index tolerant of values >= n (used only for unused table entries).
function permIndexSlow(p, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) smaller++;
    idx += smaller * FACT[n - 1 - i];
  }
  return idx;
}
// 18-move cubie permutations (corner/edge source indices), composed from BASIC.
const MOVE_CP = []; const MOVE_EP = [];
for (let m = 0; m < 18; m++) {
  const f = BASIC[(m / 3) | 0]; const times = (m % 3) + 1;
  let cp = [0, 1, 2, 3, 4, 5, 6, 7]; let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  for (let k = 0; k < times; k++) {
    const ncp = new Array(8); const nep = new Array(12);
    for (let i = 0; i < 8; i++) ncp[i] = cp[f.cp[i]];
    for (let i = 0; i < 12; i++) nep[i] = ep[f.ep[i]];
    cp = ncp; ep = nep;
  }
  MOVE_CP.push(Int8Array.from(cp)); MOVE_EP.push(Int8Array.from(ep));
}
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
  // Corner permutation moves: compose permutations directly, no allocation per entry.
  cornerMove = new Uint16Array(40320 * 18);
  {
    const p = new Int8Array(8); const q = new Int8Array(8);
    for (let c = 0; c < 40320; c++) {
      const perm = permFromIndex(c, 8);
      for (let i = 0; i < 8; i++) p[i] = perm[i];
      for (let m = 0; m < 18; m++) {
        const mc = MOVE_CP[m];
        for (let i = 0; i < 8; i++) q[i] = p[mc[i]];
        cornerMove[c * 18 + m] = permIndexFast(q, 8);
      }
    }
  }
  // Edge permutation moves (entries for non-G1 moves are unused by phase 2).
  edgeMove = new Uint16Array(40320 * 18);
  {
    const p = new Int8Array(12); const q = new Int8Array(12);
    for (let e = 0; e < 40320; e++) {
      const perm = permFromIndex(e, 8);
      for (let i = 0; i < 8; i++) p[i] = perm[i];
      p[8] = 8; p[9] = 9; p[10] = 10; p[11] = 11;
      for (let m = 0; m < 18; m++) {
        const me = MOVE_EP[m];
        for (let i = 0; i < 12; i++) q[i] = p[me[i]];
        edgeMove[e * 18 + m] = permIndexSlow(q, 8);
      }
    }
  }
  slicePermMove = buildMoveTable(24,
    (s) => {
      const ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(permFromIndex(s, 4).map((v) => v + 8));
      return [SOLVED[0].slice(), SOLVED[1].slice(), ep, SOLVED[3].slice()];
    },
    (st) => slicePermOf(st[2]));
}

// ------------------------------------------------------------------ pruning tables
function buildPrune(sizeA, sizeB, moveA, moveB, moves, maxDepth = 99) {
  const tab = new Int8Array(sizeA * sizeB).fill(-1);
  const scaledA = new Int32Array(sizeA * 18);
  for (let i = 0; i < sizeA * 18; i++) scaledA[i] = moveA[i] * sizeB;
  const qa = new Int32Array(sizeA * sizeB);
  const qb = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 0;
  tab[0] = 0; qa[tail] = 0; qb[tail] = 0; tail++;
  const nm = moves.length;
  while (head < tail) {
    const a = qa[head]; const b = qb[head]; head++;
    const d = tab[a * sizeB + b] + 1;
    if (d > maxDepth) continue;
    const a18 = a * 18; const b18 = b * 18;
    for (let k = 0; k < nm; k++) {
      const m = moves[k];
      const ni = scaledA[a18 + m] + moveB[b18 + m];
      if (tab[ni] < 0) { tab[ni] = d; qa[tail] = moveA[a18 + m]; qb[tail] = moveB[b18 + m]; tail++; }
    }
  }
  if (maxDepth < 99) {
    for (let i = 0; i < tab.length; i++) if (tab[i] < 0) tab[i] = maxDepth + 1;
  }
  return tab;
}
function buildDist(size, move, moves) {
  const tab = new Int8Array(size).fill(-1);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  tab[0] = 0; queue[tail++] = 0;
  while (head < tail) {
    const cur = queue[head++];
    const d = tab[cur] + 1;
    const c18 = cur * 18;
    for (let k = 0; k < moves.length; k++) {
      const ni = move[c18 + moves[k]];
      if (tab[ni] < 0) { tab[ni] = d; queue[tail++] = ni; }
    }
  }
  return tab;
}
const ALL18 = []; for (let m = 0; m < 18; m++) ALL18.push(m);
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
let pruneTwistSlice, pruneFlipSlice, pruneCornerSlice, pruneEdgeSlice, pruneTwistFlip, cornerDist, edgeDist;
function buildAllPruneTables() {
  pruneTwistSlice = buildPrune(2187, 495, twistMove, sliceMove, ALL18);
  pruneFlipSlice = buildPrune(2048, 495, flipMove, sliceMove, ALL18);
  pruneCornerSlice = buildPrune(40320, 24, cornerMove, slicePermMove, P2MOVES);
  pruneEdgeSlice = buildPrune(40320, 24, edgeMove, slicePermMove, P2MOVES);
  pruneTwistFlip = buildPrune(2187, 2048, twistMove, flipMove, ALL18, 8);
  cornerDist = buildDist(40320, cornerMove, P2MOVES);
  edgeDist = buildDist(40320, edgeMove, P2MOVES);
}

// ------------------------------------------------------------------ search
const FACE = new Int8Array(18);
for (let m = 0; m < 18; m++) FACE[m] = (m / 3) | 0;
// ALLOWED[(prevFace+1)*7 + (prevPrevFace+1)]: moves allowed after that history.
const ALLOWED = [];
for (let pf = -1; pf < 6; pf++) {
  for (let ppf = -1; ppf < 6; ppf++) {
    const list = [];
    for (let m = 0; m < 18; m++) {
      const f = FACE[m];
      if (f === pf) continue;
      if (ppf >= 0 && f === ppf && (f ^ 3) === pf) continue;
      list.push(m);
    }
    ALLOWED.push(Int8Array.from(list));
  }
}
const bound1 = (tw, fl, sl) => Math.max(
  pruneTwistSlice[tw * 495 + sl], pruneFlipSlice[fl * 495 + sl], pruneTwistFlip[tw * 2048 + fl]);


// ------------------------------------------------------------------ rotations
// Two extra views: the same cube conjugated by a quarter turn about the x axis
// (U axis becomes F) or about the z axis (U axis becomes R). Each view is a
// different two-phase decomposition of the same cube; solution moves map back
// by the inverse face permutation. Facelet permutations are derived from the
// cubie facelet tables and 3D sticker coordinates, with colours relabelled so
// centres stay on their standard faces.
const CORNER_POS = [[1,1,1],[-1,1,1],[-1,1,-1],[1,1,-1],[1,-1,1],[-1,-1,1],[-1,-1,-1],[1,-1,-1]];
const EDGE_POS = [[1,1,0],[0,1,1],[-1,1,0],[0,1,-1],[1,-1,0],[0,-1,1],[-1,-1,0],[0,-1,-1],[1,0,1],[-1,0,1],[-1,0,-1],[1,0,-1]];
const NORMALS = [[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]]; // U R F D L B
const STICKER = new Array(54);
for (let c = 0; c < 8; c++) for (const f of CORNER_FACELET[c]) STICKER[f] = [CORNER_POS[c], NORMALS[(f / 9) | 0]];
for (let e = 0; e < 12; e++) for (const f of EDGE_FACELET[e]) STICKER[f] = [EDGE_POS[e], NORMALS[(f / 9) | 0]];
for (let i = 0; i < 6; i++) STICKER[9 * i + 4] = [NORMALS[i], NORMALS[i]];
const STICKER_BY_KEY = new Map();
for (let f = 0; f < 54; f++) STICKER_BY_KEY.set(STICKER[f][0].join(',') + '|' + STICKER[f][1].join(','), f);
function makeView(rot) {
  const perm = new Array(54); // perm[dest] = src facelet
  for (let f = 0; f < 54; f++) {
    const dest = STICKER_BY_KEY.get(rot(STICKER[f][0]).join(',') + '|' + rot(STICKER[f][1]).join(','));
    perm[dest] = f;
  }
  const pi = new Array(6); // colour relabel: letter index -> letter index
  const faceInv = new Array(6); // rotated-frame face -> original face
  for (let f = 0; f < 6; f++) {
    const rn = rot(NORMALS[f]).join(',');
    for (let g = 0; g < 6; g++) if (NORMALS[g].join(',') === rn) { pi[f] = g; faceInv[g] = f; }
  }
  const moveMap = new Int8Array(18);
  for (let m = 0; m < 18; m++) moveMap[m] = faceInv[FACE[m]] * 3 + (m % 3);
  return { perm, pi, moveMap };
}
const VIEW_ID = { perm: null, pi: null, moveMap: Int8Array.from({ length: 18 }, (_, m) => m) };
const VIEW_RX = makeView(([x, y, z]) => [x, -z, y]);
const VIEW_RZ = makeView(([x, y, z]) => [y, -x, z]);
const VIEWS = [VIEW_ID, VIEW_RX, VIEW_RZ];
function viewFacelets(view, s) {
  if (view.perm === null) return s;
  let out = '';
  for (let d = 0; d < 54; d++) out += FACES[view.pi[FACES.indexOf(s[view.perm[d]])]];
  return out;
}

// Phase-1 stream: iterative DFS with child pre-check (a child is entered only
// when its bound fits the remaining depth) and an explicit stack, so a stream
// can pause when its work slice ends and resume exactly where it stopped.
// Work counts expanding nodes. onLeaf(path, depth) fires per phase-1 solution.
function makeStream(tw0, fl0, sl0, D) {
  const st = {
    D, lvl: -1, exhausted: false, stop: false, work: 0,
    tw: new Int32Array(16), fl: new Int32Array(16), sl: new Int32Array(16),
    pf: new Int8Array(16), ppf: new Int8Array(16), nk: new Int8Array(16),
    path: new Int8Array(16),
  };
  if (bound1(tw0, fl0, sl0) > D) { st.exhausted = true; return st; }
  st.lvl = 0;
  st.tw[0] = tw0; st.fl[0] = fl0; st.sl[0] = sl0; st.pf[0] = -1; st.ppf[0] = -1; st.nk[0] = 0;
  if (D > 0) st.work = 1;
  return st;
}
// Run the stream for at most `slice` new expanding nodes. Returns true when exhausted.
function runStream(st, slice, onLeaf) {
  if (st.exhausted) return true;
  const D = st.D;
  const tm = twistMove; const fm = flipMove; const sm = sliceMove;
  const pts = pruneTwistSlice; const pfs = pruneFlipSlice; const ptf = pruneTwistFlip;
  const allowedTab = ALLOWED; const faceTab = FACE;
  let used = 0;
  while (st.lvl >= 0) {
    const lvl = st.lvl;
    const rem = D - lvl;
    if (rem === 0) {
      if (st.tw[lvl] === 0 && st.fl[lvl] === 0 && st.sl[lvl] === 0) onLeaf(st.path, D);
      st.lvl--;
      if (st.stop) { st.exhausted = true; return true; }
      continue;
    }
    const allowed = allowedTab[(st.pf[lvl] + 1) * 7 + (st.ppf[lvl] + 1)];
    const nd = rem - 1;
    const tw18 = st.tw[lvl] * 18; const fl18 = st.fl[lvl] * 18; const sl18 = st.sl[lvl] * 18;
    let descended = false;
    while (st.nk[lvl] < allowed.length) {
      const m = allowed[st.nk[lvl]++];
      const ntw = tm[tw18 + m];
      const nsl = sm[sl18 + m];
      if (pts[ntw * 495 + nsl] > nd) continue;
      const nfl = fm[fl18 + m];
      if (pfs[nfl * 495 + nsl] > nd) continue;
      if (ptf[ntw * 2048 + nfl] > nd) continue;
      st.path[lvl] = m;
      const nl = lvl + 1;
      st.tw[nl] = ntw; st.fl[nl] = nfl; st.sl[nl] = nsl;
      st.pf[nl] = faceTab[m]; st.ppf[nl] = st.pf[lvl]; st.nk[nl] = 0;
      st.lvl = nl;
      if (nd > 0) {
        st.work++; used++;
        if (used >= slice) return false;
      }
      descended = true;
      break;
    }
    if (!descended) st.lvl--;
  }
  st.exhausted = true;
  return true;
}
function streamDepth(tw0, fl0, sl0, d, budget, onLeaf) {
  const st = makeStream(tw0, fl0, sl0, d);
  runStream(st, budget, onLeaf);
  return st;
}

// Phase 2: exact IDA* over G1 moves, with its own call counter and attempt cap.
let p2nodes = 0;
let p2budget = 0;
function dfsPhase2(cp, ep, sp, depth, prevFace, prevPrevFace, path) {
  if (++p2nodes > p2budget) return null;
  if (depth === 0) return (cp === 0 && ep === 0 && sp === 0) ? path.slice() : null;
  const bound = Math.max(pruneCornerSlice[cp * 24 + sp], pruneEdgeSlice[ep * 24 + sp]);
  if (bound > depth) return null;
  for (let k = 0; k < P2MOVES.length; k++) {
    const m = P2MOVES[k];
    const f = FACE[m];
    if (f === prevFace) continue;
    if (prevPrevFace >= 0 && f === prevPrevFace && (f ^ 3) === prevFace) continue;
    path.push(m);
    const r = dfsPhase2(cornerMove[cp * 18 + m], edgeMove[ep * 18 + m],
      slicePermMove[sp * 18 + m], depth - 1, f, prevFace, path);
    path.pop();
    if (r !== null) return r;
    if (p2nodes > p2budget) return null;
  }
  return null;
}
function searchPhase2(cp, ep, sp, maxDepth, attemptCap) {
  p2nodes = 0; p2budget = attemptCap;
  const lb = Math.max(pruneCornerSlice[cp * 24 + sp], pruneEdgeSlice[ep * 24 + sp]);
  for (let d = lb; d <= maxDepth; d++) {
    const r = dfsPhase2(cp, ep, sp, d, -1, -1, []);
    if (r !== null) return r;
    if (p2nodes > p2budget) return null;
  }
  return null;
}
const P2_ATTEMPT_NODES = 30000;

// Candidate evaluation: replay the phase-1 path on cubie buffers (no allocation),
// derive phase-2 coordinates, filter by lb2, run phase 2 against the target.
const cpBufA = new Int8Array(8); const cpBufB = new Int8Array(8);
const epBufA = new Int8Array(12); const epBufB = new Int8Array(12);
const spTmp = new Int8Array(4);
function evalCandidate(cube, view, path, len, d) {
  if (d >= 11) view.candDeep++;
  const need = cube.target - d;
  if (need < 0) return;
  let cp2 = view.cpCoord0;
  for (let k = 0; k < len; k++) cp2 = cornerMove[cp2 * 18 + path[k]];
  if (cornerDist[cp2] > need) return;
  let ep = epBufA; let epN = epBufB;
  for (let i = 0; i < 12; i++) ep[i] = view.ep0[i];
  for (let k = 0; k < len; k++) {
    const me = MOVE_EP[path[k]];
    for (let i = 0; i < 12; i++) epN[i] = ep[me[i]];
    const te = ep; ep = epN; epN = te;
  }
  const ep2 = permIndexFast(ep, 8);
  if (edgeDist[ep2] > need) return;
  for (let i = 0; i < 4; i++) spTmp[i] = ep[8 + i] - 8;
  const sp2 = permIndexFast(spTmp, 4);
  const lb2 = Math.max(pruneCornerSlice[cp2 * 24 + sp2], pruneEdgeSlice[ep2 * 24 + sp2]);
  if (lb2 > need) return;
  const p2 = searchPhase2(cp2, ep2, sp2, need, P2_ATTEMPT_NODES);
  if (p2 !== null && (cube.best === null || d + p2.length < cube.best.length)) {
    const mm = view.moveMap;
    const full = new Array(len + p2.length);
    for (let k = 0; k < len; k++) full[k] = mm[path[k]];
    for (let k = 0; k < p2.length; k++) full[len + k] = mm[p2[k]];
    cube.best = full;
    cube.target = cube.best.length - 1;
    if (d === 13) view.improved13 = true;
    if (DEBUG) console.error(`  IMPROVE view=${view.vi} d=${d} total=${cube.best.length} streamWork=${view.stream13 ? view.stream13.work : -1}`);
  }
}

// Stage A: exhaustive phase-1 depths d1..12. Stage B: depth 13 under a work budget.
const DEBUG = process.env.RUBIKS_DEBUG === '1';
function makeViewCtx(state, vi) {
  const [cp, co, ep, eo] = state;
  return {
    vi, cp0: cp, ep0: ep, cpCoord0: cornerPermOf(cp),
    tw0: twistOf(co), fl0: flipOf(eo), sl0: sliceOf(ep),
    d1: -1, workA: 0, workB: 0, improved13: false, stream13: null, candDeep: 0, workDeep: 0, cand13: 0,
    moveMap: VIEWS[vi].moveMap,
  };
}
function stageAView(cube, view) {
  const lb = bound1(view.tw0, view.fl0, view.sl0);
  for (let d = lb; d <= 12; d++) {
    let found = false;
    const st = makeStream(view.tw0, view.fl0, view.sl0, d);
    runStream(st, 50000000, () => { found = true; st.stop = true; });
    if (found) { view.d1 = d; break; }
  }
  if (view.d1 < 0) return;
  const exhaustiveTo = view.vi === 0 ? Math.min(view.d1 + 3, 12) : Math.min(view.d1 + 2, 12);
  for (let d = view.d1; d <= 12; d++) {
    if (cube.best !== null && cube.best.length <= 16 && d > exhaustiveTo) break;
    if (view.vi > 0 && cube.best !== null && cube.best.length <= 16) break;
    const budget = d <= exhaustiveTo ? 50000000 : 900000;
    const candBefore = view.candDeep;
    const st = streamDepth(view.tw0, view.fl0, view.sl0, d, budget, (p, len) => evalCandidate(cube, view, p, len, d));
    view.workA += st.work;
    if (d >= 11) view.workDeep += st.work;
    if (DEBUG) console.error(`  A v${view.vi} d=${d} work=${st.work} best=${cube.best === null ? '-' : cube.best.length}`);
  }
}
function fallback(cube) {
  // Guarantee an answer when streaming found none (phase-2 caps rejected all).
  const view = cube.views[0];
  for (let d = Math.max(view.d1, 0); d <= 14; d++) {
    let first = null;
    const st = makeStream(view.tw0, view.fl0, view.sl0, d);
    runStream(st, 50000000, (p, len) => { first = Array.from(p.slice(0, len)); st.stop = true; });
    if (first === null) continue;
    let cp2 = view.cpCoord0;
    for (let k = 0; k < first.length; k++) cp2 = cornerMove[cp2 * 18 + first[k]];
    let ep = epBufA; let epN = epBufB;
    for (let i = 0; i < 12; i++) ep[i] = view.ep0[i];
    for (let k = 0; k < first.length; k++) {
      const me = MOVE_EP[first[k]];
      for (let i = 0; i < 12; i++) epN[i] = ep[me[i]];
      const te = ep; ep = epN; epN = te;
    }
    for (let i = 0; i < 4; i++) spTmp[i] = ep[8 + i] - 8;
    const p2 = searchPhase2(cp2, permIndexFast(ep, 8), permIndexFast(spTmp, 4), 22 - d, 3000000);
    if (p2 !== null) { cube.best = first.concat(p2); return; }
  }
}

// ------------------------------------------------------------------ driver
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Total phase-1 work (expanding nodes) budgeted to the depth-13 stage across
// the whole set and all views. Deterministic: budgets depend only on search
// results, never the wall clock.
const POOL13 = 52000000;

buildAllMoveTables();
buildAllPruneTables();
const ids = readdirSync(I).sort();
const cubes = [];
for (const id of ids) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = { id, best: null, target: 22, views: [], idStageABest: null };
  for (let vi = 0; vi < 3; vi++) {
    const state = fromFacelets(viewFacelets(VIEWS[vi], facelets));
    if (state === null) throw new Error(`${id}/cube.txt names no cube`);
    cube.views.push(makeViewCtx(state, vi));
  }
  cubes.push(cube);
}
// Stage A: identity view exhaustively to depth 12 (as the previous version),
// then the two rotated views with capped deep depths.
for (const cube of cubes) {
  if (DEBUG) console.error(`== ${cube.id}`);
  stageAView(cube, cube.views[0]);
  cube.idStageABest = cube.best === null ? null : cube.best.length;
  stageAView(cube, cube.views[1]);
  stageAView(cube, cube.views[2]);
  if (DEBUG) console.error(`  A done best=${cube.best === null ? '-' : cube.best.length} workA=${cube.views.map((v) => v.workA).join('/')}`);
}
// Stage B: depth-13 streams from one shared work pool. Identity streams of
// cubes the rotated views did not already improve first receive a base slice
// matching the previous version's depth-13 reach (so no cube can fall behind
// that version); then all active streams share the pool in slices weighted by
// their measured candidate density and the phase-2 length they still need.
// A stream stops on its first depth-13 improvement, on exhaustion, or at the
// per-stream cap; a cube stops at 17.
const CAP13 = 12000000;
const BASE13 = 5000000;
const ROUND13 = 1200000;
let pool = POOL13;
const active = [];
for (const cube of cubes) {
  if (cube.best !== null && cube.best.length <= 17) continue;
  for (const view of cube.views) {
    if (view.d1 < 0) continue;
    view.stream13 = makeStream(view.tw0, view.fl0, view.sl0, 13);
    if (!view.stream13.exhausted) active.push({ cube, view });
  }
}
function runSlice(entry, slice) {
  const { cube, view } = entry;
  const before = view.workB;
  const candBefore = view.candDeep;
  const done = runStream(view.stream13, slice, (p, len) => {
    evalCandidate(cube, view, p, len, 13);
    if (view.improved13 || (cube.best !== null && cube.best.length <= 17)) view.stream13.stop = true;
  });
  view.workB = view.stream13.work;
  view.cand13 += view.candDeep - candBefore;
  pool -= view.workB - before;
  return done || view.improved13 || view.workB >= CAP13 || (cube.best !== null && cube.best.length <= 17);
}
function needRate(cube) {
  // Rough probability that one phase-1 candidate yields a phase-2 solution
  // short enough to improve the cube, by the phase-2 length still needed.
  const need = cube.target - 13;
  if (need >= 6) return 1 / 120000;
  if (need === 5) return 1 / 350000;
  if (need === 4) return 1 / 1000000;
  return 1 / 3000000;
}
function streamWeight(entry) {
  // Marginal improvement probability per work unit: rate x exp(-rate x work),
  // the water-filling weight for an exponential race between streams.
  const { cube, view } = entry;
  const density = (view.candDeep + 200) / (view.workDeep + view.workB + 200000);
  const rate = density * needRate(cube);
  return Math.sqrt(rate) * Math.exp(-rate * view.workB);
}
// Base slices for identity streams the rotated views did not improve on.
for (let i = active.length - 1; i >= 0; i--) {
  if (pool <= 0) break;
  const { cube, view } = active[i];
  const viewsHelped = cube.best !== null && (cube.idStageABest === null || cube.best.length < cube.idStageABest);
  if (view.vi !== 0 || viewsHelped) continue;
  const base = cube.best !== null && cube.best.length >= 20 ? BASE13 : 3200000;
  if (runSlice(active[i], Math.min(base, pool))) active.splice(i, 1);
}
while (pool > 0 && active.length > 0) {
  let totalWeight = 0;
  for (const e of active) totalWeight += streamWeight(e);
  const roundPool = Math.min(ROUND13, pool);
  for (let i = active.length - 1; i >= 0; i--) {
    if (pool <= 0) break;
    const w = streamWeight(active[i]);
    const slice = Math.max(40000, Math.floor(roundPool * w / totalWeight));
    if (runSlice(active[i], Math.min(slice, pool))) active.splice(i, 1);
  }
}
for (const cube of cubes) {
  if (cube.best === null) fallback(cube);
  if (DEBUG) console.error(`== ${cube.id} final best=${cube.best === null ? '-' : cube.best.length} workB=${cube.views.map((v) => v.workB).join('/')}`);
}
for (const cube of cubes) {
  mkdirSync(join(O, cube.id), { recursive: true });
  writeFileSync(join(O, cube.id, 'solution.txt'), (cube.best ?? []).map(moveName).join(' ') + '\n');
}
