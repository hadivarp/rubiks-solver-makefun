// rubiks-cube-solver-01: Kociemba's two-phase algorithm, searched over the six views of each cube (the
// three choices of the U/D axis, each also inverted) interleaved by phase-1 depth, so the shallow search
// of every view runs before any deep one and the shortest solution found anywhere bounds the rest.
//
// The cubie model, the coordinates, the move tables and the phase-2 pruning tables follow cubejs 1.3.2
// (MIT, "Copyright (c) 2013-2017 Petri Lehtinen", "Copyright (c) 2018 Ludovic Fernandez"), which is also
// what the kit's house baseline is built on. The phase-1 bound adds the twist x flip table to cubejs's
// twist x slice and flip x slice, as min2phase does.
//
// The search is budgeted in nodes, never in wall-clock time, so the two graded executions answer
// identically. Every instance is first solved by a cheap guaranteed pass, so an answer always exists
// before the budgeted search begins and the budget can never leave an instance unanswered.
//
// Local run on the practice set:
//   mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- the cube (the kit's cube.mjs contract)

const FACES = 'URFDLB';
const f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
  [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
  [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
  [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
];
const EDGE_FACELET = [
  [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
  [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
  [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

/** The six face turns as cubie permutations and orientation changes (U R F D L B). */
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

const newCube = () => ({ cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] });
const cloneCube = (c) => ({ cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() });

function cornerMultiply(c, m) {
  const cp = new Array(8), co = new Array(8);
  for (let to = 0; to < 8; to++) { const from = m.cp[to]; cp[to] = c.cp[from]; co[to] = (c.co[from] + m.co[to]) % 3; }
  c.cp = cp; c.co = co;
  return c;
}
function edgeMultiply(c, m) {
  const ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 12; to++) { const from = m.ep[to]; ep[to] = c.ep[from]; eo[to] = (c.eo[from] + m.eo[to]) % 2; }
  c.ep = ep; c.eo = eo;
  return c;
}
/** Move number m: face x 3 + power (0 a quarter turn, 1 a half, 2 a counter-quarter). */
function turn(c, m) {
  const b = BASIC[(m / 3) | 0];
  for (let k = 0; k <= m % 3; k++) { cornerMultiply(c, b); edgeMultiply(c, b); }
  return c;
}
const applyMoves = (c, ms) => { for (let i = 0; i < ms.length; i++) turn(c, ms[i]); return c; };
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}
function fromFacelets(s) {
  const c = newCube();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]], c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === c1 && cc[2] === c2);
    if (j < 0) return null;
    c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.indexOf(a + b), o = 0;
    if (j < 0) { j = EDGE_COLOR.indexOf(b + a); o = 1; }
    if (j < 0) return null;
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------- the six views

// The two non-trivial whole-cube rotations about the URF-DBL diagonal, as facelet permutations and face
// maps (derived from the net's geometry: new[PERM[i]] = FACES[FACE[old letter]]).
const ROT_PERM = [
  null,
  [24, 21, 18, 25, 22, 19, 26, 23, 20, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 12, 9, 16, 13, 10, 17, 14, 11, 51, 48, 45, 52, 49, 46, 53, 50, 47, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 41, 44, 37, 40, 43, 36, 39, 42],
  [17, 16, 15, 14, 13, 12, 11, 10, 9, 20, 23, 26, 19, 22, 25, 18, 21, 24, 2, 5, 8, 1, 4, 7, 0, 3, 6, 36, 37, 38, 39, 40, 41, 42, 43, 44, 51, 48, 45, 52, 49, 46, 53, 50, 47, 29, 32, 35, 28, 31, 34, 27, 30, 33],
];
const ROT_FACE = [[0, 1, 2, 3, 4, 5], [2, 0, 1, 5, 3, 4], [1, 2, 0, 4, 5, 3]];
const ROT_FACE_INV = ROT_FACE.map((m) => { const inv = new Array(6); for (let i = 0; i < 6; i++) inv[m[i]] = i; return inv; });

function rotateFacelets(s, k) {
  if (k === 0) return s;
  const perm = ROT_PERM[k], face = ROT_FACE[k], out = new Array(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = FACES[face[FACES.indexOf(s[i])]];
  return out.join('');
}
/** The cube that undoes c. */
function invertCube(c) {
  const r = newCube();
  for (let i = 0; i < 8; i++) { r.cp[c.cp[i]] = i; r.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[c.ep[i]] = i; r.eo[c.ep[i]] = c.eo[i]; }
  return r;
}
const invertMoves = (ms) => ms.slice().reverse().map((m) => (m % 3 === 1 ? m : m % 3 === 0 ? m + 2 : m - 2));

/** The six views of a facelet string: each view's cube, and how to name its moves back in the base frame. */
function viewsOf(facelets) {
  const out = [];
  for (let k = 0; k < 3; k++) {
    const rc = fromFacelets(rotateFacelets(facelets, k));
    const back = (ms) => ms.map((m) => ROT_FACE_INV[k][(m / 3) | 0] * 3 + (m % 3));
    out.push({ cube: rc, back });
    out.push({ cube: invertCube(rc), back: (ms) => back(invertMoves(ms)) });
  }
  return out;
}

// ---------------------------------------------------------------- coordinates and tables (cubejs's)

const N_TWIST = 2187, N_FLIP = 2048, N_SLICE1 = 495, N_SLICE2 = 24, N_FRtoBR = 11880;
const N_URFtoDLF = 20160, N_URtoDF = 20160;

const Cnk = (n, k) => { if (n < k) return 0; if (k > n / 2) k = n - k; let s = 1; for (let i = n, j = 1; i !== n - k; i--, j++) { s *= i; s /= j; } return s; };
const factorial = (n) => { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; };
const rotateLeft = (a, l, r) => { const t = a[l]; for (let i = l; i < r; i++) a[i] = a[i + 1]; a[r] = t; };
const rotateRight = (a, l, r) => { const t = a[r]; for (let i = r; i > l; i--) a[i] = a[i - 1]; a[l] = t; };

/** cubejs's permutationIndex: {get, set} for the cubies start..end of the corners or the edges. */
function permutationIndex(corners, start, end, fromEnd) {
  const maxOur = end - start, maxB = factorial(maxOur + 1), maxAll = corners ? 7 : 11, name = corners ? 'cp' : 'ep';
  const our = new Array(maxOur + 1).fill(0);
  return {
    set(cube, index) {
      for (let i = 0; i <= maxOur; i++) our[i] = i + start;
      let b = index % maxB, a = (index / maxB) | 0;
      const perm = cube[name];
      for (let i = 0; i <= maxAll; i++) perm[i] = -1;
      for (let j = 1; j <= maxOur; j++) { let k = b % (j + 1); b = (b / (j + 1)) | 0; while (k-- > 0) rotateRight(our, 0, j); }
      let x = maxOur;
      if (fromEnd) { for (let j = 0; j <= maxAll; j++) { const c = Cnk(maxAll - j, x + 1); if (a - c >= 0) { perm[j] = our[maxOur - x]; a -= c; x--; } } }
      else { for (let j = maxAll; j >= 0; j--) { const c = Cnk(j, x + 1); if (a - c >= 0) { perm[j] = our[x]; a -= c; x--; } } }
      return cube;
    },
    get(cube) {
      const perm = cube[name];
      for (let i = 0; i <= maxOur; i++) our[i] = -1;
      let a = 0, b = 0, x = 0;
      if (fromEnd) { for (let j = maxAll; j >= 0; j--) if (start <= perm[j] && perm[j] <= end) { a += Cnk(maxAll - j, x + 1); our[maxOur - x] = perm[j]; x++; } }
      else { for (let j = 0; j <= maxAll; j++) if (start <= perm[j] && perm[j] <= end) { a += Cnk(j, x + 1); our[x] = perm[j]; x++; } }
      for (let j = maxOur; j >= 0; j--) { let k = 0; while (our[j] !== start + j) { rotateLeft(our, 0, j); k++; } b = (j + 1) * b + k; }
      return a * maxB + b;
    },
  };
}

const C_URFtoDLF = permutationIndex(true, 0, 5, false);
const C_URtoUL = permutationIndex(false, 0, 2, false);
const C_UBtoDF = permutationIndex(false, 3, 5, false);
const C_URtoDF = permutationIndex(false, 0, 5, false);
const C_FRtoBR = permutationIndex(false, 8, 11, true);

const getTwist = (c) => { let v = 0; for (let i = 0; i <= 6; i++) v = 3 * v + c.co[i]; return v; };
const setTwist = (c, v) => { let p = 0; for (let i = 6; i >= 0; i--) { const o = v % 3; v = (v / 3) | 0; c.co[i] = o; p += o; } c.co[7] = (3 - (p % 3)) % 3; return c; };
const getFlip = (c) => { let v = 0; for (let i = 0; i <= 10; i++) v = 2 * v + c.eo[i]; return v; };
const setFlip = (c, v) => { let p = 0; for (let i = 10; i >= 0; i--) { const o = v % 2; v = (v / 2) | 0; c.eo[i] = o; p += o; } c.eo[11] = (2 - (p % 2)) % 2; return c; };
const cornerParity = (c) => { let s = 0; for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (c.cp[j] > c.cp[i]) s++; return s % 2; };

// PARITY[parity * 18 + m]: a quarter turn flips the corner permutation's parity, a half turn does not.
const PARITY = new Uint8Array(36);
for (let m = 0; m < 18; m++) { const half = m % 3 === 1 ? 1 : 0; PARITY[m] = half ? 0 : 1; PARITY[18 + m] = half ? 1 : 0; }
/** The face a move turns. */
const FACE_OF = new Uint8Array(18);
for (let m = 0; m < 18; m++) FACE_OF[m] = (m / 3) | 0;
/** Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2. */
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (let i = 0; i < MOVES2.length; i++) IN_MOVES2[MOVES2[i]] = 1;
/** The moves allowed after a move of face `last` (no face twice running, opposite faces only U D, R L, F B). */
const NEXT1 = [];
const NEXT2 = [];
for (let last = 0; last <= 6; last++) {
  const a = [], b = [];
  for (let face = 0; face < 6; face++) if (last === 6 || (face !== last && face !== last - 3)) for (let p = 0; p < 3; p++) a.push(face * 3 + p);
  for (let i = 0; i < MOVES2.length; i++) { const m = MOVES2[i], face = (m / 3) | 0; if (last === 6 || (face !== last && face !== last - 3)) b.push(m); }
  NEXT1.push(Int32Array.from(a));
  NEXT2.push(Int32Array.from(b));
}

let TW, FL, SLICE, FRBR, UDLF, UDF, UUL, UBD, MERGE, P_TS, P_FS, P_TF, P_CS, P_ES;
// The same three tables unpacked, read only where a search starts: one byte beats walking down to the
// goal, and they are touched too rarely to crowd the packed ones out of cache.
let X_TS, X_FS, X_TF;

/**
 * A move changes a pruning table's value by exactly -1, 0 or +1, so storing the value modulo 3 (two
 * bits) is enough to carry the exact value down a path: the three phase-1 tables shrink from 6.57 MB
 * to 1.64 MB, which is the difference between missing cache on every node and not.
 * ADJ[(stored << 4) | value] is the child's exact value.
 */
const ADJ = new Uint8Array(48);
for (let g = 0; g < 3; g++) for (let d = 0; d < 16; d++) ADJ[(g << 4) | d] = d + ((g - (d % 3) + 4) % 3) - 1;

function pack2(exact) {
  const out = new Uint8Array((exact.length + 3) >> 2);
  for (let i = 0; i < exact.length; i++) out[i >> 2] |= (exact[i] % 3) << ((i & 3) << 1);
  return out;
}
const P2 = (tab, i) => (tab[i >> 2] >> ((i & 3) << 1)) & 3;


function moveTable(corners, coord, size) {
  const table = new Uint16Array(size * 18), cube = newCube();
  for (let i = 0; i < size; i++) {
    coord.set(cube, i);
    for (let j = 0; j < 6; j++) {
      for (let k = 0; k < 3; k++) { if (corners) cornerMultiply(cube, BASIC[j]); else edgeMultiply(cube, BASIC[j]); table[i * 18 + j * 3 + k] = coord.get(cube); }
      if (corners) cornerMultiply(cube, BASIC[j]); else edgeMultiply(cube, BASIC[j]);
    }
  }
  return table;
}
const coordTwist = { get: getTwist, set: setTwist };
const coordFlip = { get: getFlip, set: setFlip };

function initTables() {
  TW = moveTable(true, coordTwist, N_TWIST);
  FL = moveTable(false, coordFlip, N_FLIP);
  FRBR = moveTable(false, C_FRtoBR, N_FRtoBR);
  UDLF = moveTable(true, C_URFtoDLF, N_URFtoDLF);
  UDF = moveTable(false, C_URtoDF, N_URtoDF);
  UUL = moveTable(false, C_URtoUL, 1320);
  UBD = moveTable(false, C_UBtoDF, 1320);
  SLICE = new Uint16Array(N_SLICE1 * 18);
  for (let s = 0; s < N_SLICE1; s++) for (let m = 0; m < 18; m++) SLICE[s * 18 + m] = (FRBR[s * 24 * 18 + m] / 24) | 0;
  MERGE = new Int16Array(336 * 336);
  const a = newCube(), b = newCube();
  for (let x = 0; x < 336; x++) for (let y = 0; y < 336; y++) {
    C_URtoUL.set(a, x); C_UBtoDF.set(b, y);
    let bad = false;
    for (let i = 0; i < 8; i++) if (a.ep[i] !== -1) { if (b.ep[i] !== -1) { bad = true; break; } b.ep[i] = a.ep[i]; }
    MERGE[x * 336 + y] = bad ? -1 : C_URtoDF.get(b);
  }

  // Each pruning table by one breadth-first pass over a FIFO queue, the transition written out in the
  // loop: a shared helper taking a closure costs more time than every table together.
  let q, head, tail, i, d, m, j;

  P_TS = new Uint8Array(N_TWIST * N_SLICE1).fill(255);
  q = new Int32Array(P_TS.length); P_TS[0] = 0; q[0] = 0; head = 0; tail = 1;
  while (head < tail) {
    i = q[head++]; d = P_TS[i] + 1;
    const tb = ((i / N_SLICE1) | 0) * 18, sb = (i % N_SLICE1) * 18;
    for (m = 0; m < 18; m++) { j = TW[tb + m] * N_SLICE1 + SLICE[sb + m]; if (P_TS[j] === 255) { P_TS[j] = d; q[tail++] = j; } }
  }
  P_FS = new Uint8Array(N_FLIP * N_SLICE1).fill(255);
  q = new Int32Array(P_FS.length); P_FS[0] = 0; q[0] = 0; head = 0; tail = 1;
  while (head < tail) {
    i = q[head++]; d = P_FS[i] + 1;
    const fb = ((i / N_SLICE1) | 0) * 18, sb = (i % N_SLICE1) * 18;
    for (m = 0; m < 18; m++) { j = FL[fb + m] * N_SLICE1 + SLICE[sb + m]; if (P_FS[j] === 255) { P_FS[j] = d; q[tail++] = j; } }
  }
  P_TF = new Uint8Array(N_TWIST * N_FLIP).fill(255);
  q = new Int32Array(P_TF.length); P_TF[0] = 0; q[0] = 0; head = 0; tail = 1;
  while (head < tail) {
    i = q[head++]; d = P_TF[i] + 1;
    const tb = ((i / N_FLIP) | 0) * 18, fb = (i % N_FLIP) * 18;
    for (m = 0; m < 18; m++) { j = TW[tb + m] * N_FLIP + FL[fb + m]; if (P_TF[j] === 255) { P_TF[j] = d; q[tail++] = j; } }
  }
  P_CS = new Uint8Array(N_SLICE2 * N_URFtoDLF * 2).fill(255);
  q = new Int32Array(P_CS.length); P_CS[0] = 0; q[0] = 0; head = 0; tail = 1;
  while (head < tail) {
    i = q[head++]; d = P_CS[i] + 1;
    const par = i % 2, sb = (((i / 2) | 0) % N_SLICE2) * 18, cb = ((i / 2 / N_SLICE2) | 0) * 18;
    for (let k = 0; k < 10; k++) { m = MOVES2[k]; j = (UDLF[cb + m] * N_SLICE2 + FRBR[sb + m]) * 2 + PARITY[par * 18 + m]; if (P_CS[j] === 255) { P_CS[j] = d; q[tail++] = j; } }
  }
  P_ES = new Uint8Array(N_SLICE2 * N_URtoDF * 2).fill(255);
  q = new Int32Array(P_ES.length); P_ES[0] = 0; q[0] = 0; head = 0; tail = 1;
  while (head < tail) {
    i = q[head++]; d = P_ES[i] + 1;
    const par = i % 2, sb = (((i / 2) | 0) % N_SLICE2) * 18, cb = ((i / 2 / N_SLICE2) | 0) * 18;
    for (let k = 0; k < 10; k++) { m = MOVES2[k]; j = (UDF[cb + m] * N_SLICE2 + FRBR[sb + m]) * 2 + PARITY[par * 18 + m]; if (P_ES[j] === 255) { P_ES[j] = d; q[tail++] = j; } }
  }
  X_TS = P_TS; X_FS = P_FS; X_TF = P_TF;
  P_TS = pack2(P_TS); P_FS = pack2(P_FS); P_TF = pack2(P_TF);
}

/** The three phase-1 values of a state, exact, read straight off the unpacked tables. */
function prunAt(twist, flip, slice) {
  return [X_TS[twist * N_SLICE1 + slice], X_FS[flip * N_SLICE1 + slice], X_TF[twist * N_FLIP + flip]];
}


// ---------------------------------------------------------------- the search

/** The UD-slice coordinate: which four slots hold the four slice edges, 0 to 494. */
const getSlice = (c) => { let a = 0, x = 0; for (let j = 11; j >= 0; j--) if (c.ep[j] >= 8) { a += Cnk(11 - j, x + 1); x++; } return a; };

const PATH = new Int32Array(64);

/** One view's starting coordinates, with the three phase-1 values the packed tables need to start from. */
function viewState(v) {
  const c = v.cube, twist = getTwist(c), flip = getFlip(c), slice = getSlice(c);
  const p = prunAt(twist, flip, slice);
  return {
    back: v.back, flip, twist, slice, frtobr: C_FRtoBR.get(c),
    parity: cornerParity(c), urftodlf: C_URFtoDLF.get(c), urtoul: C_URtoUL.get(c), ubtodf: C_UBtoDF.get(c),
    pts: p[0], pfs: p[1], ptf: p[2],
  };
}

/** The largest of the three phase-1 bounds at a state: a lower bound on its phase 1. */
function quickBound(c) {
  const p = prunAt(getTwist(c), getFlip(c), getSlice(c));
  return p[0] > p[1] ? (p[0] > p[2] ? p[0] : p[2]) : (p[1] > p[2] ? p[1] : p[2]);
}

const dist2 = (urtodf, urftodlf, frtobr, parity) => {
  const a = P_ES[(N_SLICE2 * urtodf + frtobr) * 2 + parity], b = P_CS[(N_SLICE2 * urftodlf + frtobr) * 2 + parity];
  return a > b ? a : b;
};

/**
 * The shortest solution the search finds for the given views, within `maxLength` moves and `nodes`
 * search nodes: phase 1 to the subgroup <U, D, R2, F2, L2, B2> by iterative deepening, then phase 2
 * inside the moves left, every view searched at phase-1 depth 0 before any at depth 1, and so on, so
 * a bound found anywhere prunes everywhere. With `first` it stops at its first solution. The caller
 * passes no budget for the pass that must answer, so a budget can never leave an instance unanswered.
 * {moves, nodes, done}.
 */
function solve(views, maxLength, nodes, maxD1, maxD2, first) {
  const states = views;
  let best = null, bestLen = maxLength + 1, spent = 0, stop = false, cur = null;

  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, last) {
    if (++spent > nodes) { stop = true; return false; }
    if (togo === 0) return urtodf === 0 && urftodlf === 0 && frtobr === 0;
    if (dist2(urtodf, urftodlf, frtobr, parity) > togo) return false;
    const next = NEXT2[last], eb = urtodf * 18, cb = urftodlf * 18, mb = frtobr * 18, pb = parity * 18;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      PATH[depth] = m;
      if (phase2(depth + 1, togo - 1, UDF[eb + m], UDLF[cb + m], FRBR[mb + m], PARITY[pb + m], FACE_OF[m])) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = cur.urftodlf, frtobr = cur.frtobr, parity = cur.parity, urtoul = cur.urtoul, ubtodf = cur.ubtodf;
    for (let i = 0; i < d1; i++) {
      const m = PATH[i];
      urftodlf = UDLF[urftodlf * 18 + m]; frtobr = FRBR[frtobr * 18 + m]; parity = PARITY[parity * 18 + m];
      urtoul = UUL[urtoul * 18 + m]; ubtodf = UBD[ubtodf * 18 + m];
    }
    const urtodf = MERGE[urtoul * 336 + ubtodf];
    const last = d1 === 0 ? 6 : FACE_OF[PATH[d1 - 1]];
    const lim = bestLen - d1 < maxD2 + 1 ? bestLen - d1 : maxD2 + 1;
    for (let d2 = dist2(urtodf, urftodlf, frtobr, parity); d2 < lim; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        bestLen = d1 + d2;
        best = cur.back(Array.prototype.slice.call(PATH.subarray(0, bestLen)));
        if (first) stop = true;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last, pts, pfs, ptf) {
    if (stop) return;
    if (++spent > nodes) { stop = true; return; }
    if (togo === 0) {
      if (flip === 0 && twist === 0 && slice === 0 && (depth === 0 || IN_MOVES2[PATH[depth - 1]] === 0)) startPhase2(depth);
      return;
    }
    const next = NEXT1[last], fb = flip * 18, tb = twist * 18, sb = slice * 18;
    const bts = pts << 0, bfs = pfs << 0, btf = ptf << 0;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const nf = FL[fb + m], nt = TW[tb + m], ns = SLICE[sb + m];
      let i = N_SLICE1 * nt + ns;
      const a = ADJ[(((P_TS[i >> 2] >> ((i & 3) << 1)) & 3) << 4) | bts];
      if (a >= togo) continue;
      i = N_SLICE1 * nf + ns;
      const b = ADJ[(((P_FS[i >> 2] >> ((i & 3) << 1)) & 3) << 4) | bfs];
      if (b >= togo) continue;
      i = nt * N_FLIP + nf;
      const c = ADJ[(((P_TF[i >> 2] >> ((i & 3) << 1)) & 3) << 4) | btf];
      if (c >= togo) continue;
      PATH[depth] = m;
      phase1(depth + 1, togo - 1, nf, nt, ns, FACE_OF[m], a, b, c);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 <= maxD1 && !stop && d1 < bestLen; d1++) {
    for (let i = 0; i < states.length; i++) {
      cur = states[i];
      phase1(0, d1, cur.flip, cur.twist, cur.slice, 6, cur.pts, cur.pfs, cur.ptf);
      if (stop) break;
    }
  }
  return { moves: best, nodes: spent, done: !stop };
}

export function tablesFor() { return { TW, FL, SLICE, FRBR, P_TS, P_FS, P_TF }; }

// ---------------------------------------------------------------- the entry

/**
 * The budget, in search nodes, for the whole set: spent instance by instance, each instance taking an
 * equal share of what is left, so an instance that finishes early hands the rest on. Nodes, not
 * seconds: the grade runs the entry twice and the two runs must answer identically.
 */
const BUDGET = 5e7;
/** How much of an instance's share the plain six-view search takes before the tails start. */
const BASE_SHARE = 0.25;
/** Phase-1 depth: 12 for the plain search, shallower under a tail, where the budget buys breadth. */
const MAX_D1 = 12;
const TAIL_D1 = 9;
/** Phase 2 never needs more than 18 moves; the budgeted search caps it where min2phase does. */
const MAX_D2_SAFE = 18;
const MAX_D2 = 13;
/** The longest tail of free moves after phase 2. */
const TAIL_MAX = 2;
/** Nodes one (tail, view) search may spend. Depth per tail beats spreading the share over all of them. */
const TAIL_NODES = 5000;

/** Tails by length, built from the front, with no cancelling neighbours inside the tail. */
function tailsUpTo(n) {
  const byLen = [[[]]];
  for (let L = 1; L <= n; L++) {
    const out = [];
    for (const p of byLen[L - 1]) {
      const head = p.length ? (p[0] / 3) | 0 : -1;
      for (let m = 0; m < 18; m++) { const fc = (m / 3) | 0; if (head === -1 || (fc !== head && fc !== head - 3)) out.push([m].concat(p)); }
    }
    byLen.push(out);
  }
  return byLen;
}
const TAILS = tailsUpTo(TAIL_MAX);
/** How many (tail, view) searches the sandwich pass makes, so the budget can be spread over them. */
let TAIL_SEARCHES = 0;
for (let L = 1; L <= TAIL_MAX; L++) TAIL_SEARCHES += TAILS[L].length * 6;
const ID_BACK = (ms) => ms;

/** T o C, the tail applied on the solved side: a solution of it, with T after, solves C. */
function leftMultiply(tailCube, c) {
  const x = cloneCube(tailCube);
  cornerMultiply(x, c); edgeMultiply(x, c);
  return x;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

initTables();
const ids = readdirSync(I).sort();
let left = BUDGET;
for (let n = 0; n < ids.length; n++) {
  const id = ids[n];
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const views = viewsOf(facelets);
  const states = views.map((v) => viewState({ cube: v.cube, back: ID_BACK }));
  const share = Math.floor(left / (ids.length - n));
  let spent = 0;

  // A guaranteed answer first, from one view, stopping at its first solution: phase 1 always reaches
  // the subgroup inside 12 moves and phase 2 always leaves it inside 18, so this cannot come back
  // empty, and nothing after it is allowed to run long enough to leave the instance unanswered.
  let g = solve(states.slice(0, 1), 22, Infinity, MAX_D1, MAX_D2_SAFE, true);
  if (g.moves === null) g = solve(states.slice(0, 1), 30, Infinity, MAX_D1, MAX_D2_SAFE, true);
  let bestLen = g.moves.length;
  let best = views[0].back(g.moves);

  // The plain six-view search, phase 1 as deep as it goes.
  const r0 = solve(states, bestLen - 1, Math.floor(share * BASE_SHARE), MAX_D1, MAX_D2, false);
  spent += r0.nodes;
  if (r0.moves !== null) { bestLen = r0.moves.length; best = null; }
  if (best === null) {
    best = views[0].back(g.moves); bestLen = g.moves.length;
    for (let i = 0; i < states.length; i++) {
      const r = solve([states[i]], bestLen - 1, Math.floor(share * BASE_SHARE / states.length), MAX_D1, MAX_D2, false);
      spent += r.nodes;
      if (r.moves !== null) { bestLen = r.moves.length; best = views[i].back(r.moves); }
    }
  }

  // Then the G1 sandwich: a tail of free moves after phase 2. Each tail's search is bounded by what
  // the tail leaves of the best known solution, so a tail that leads nowhere costs almost nothing.
  const perTail = TAIL_NODES;
  for (let L = 1; L <= TAIL_MAX && spent < share; L++) {
    for (let ti = 0; ti < TAILS[L].length && spent < share; ti++) {
      const T = TAILS[L][ti];
      const tc = applyMoves(newCube(), T);
      for (let vi = 0; vi < views.length; vi++) {
        const st = viewState({ cube: leftMultiply(tc, views[vi].cube), back: ID_BACK });
        const r = solve([st], bestLen - 1 - L, perTail, TAIL_D1, MAX_D2, false);
        spent += r.nodes;
        if (r.moves !== null) { const sv = r.moves.concat(T); bestLen = sv.length; best = views[vi].back(sv); }
      }
    }
  }

  left -= spent < share ? spent : share;
  if (left < 0) left = 0;
  // never answer with something that does not solve the cube
  const check = fromFacelets(facelets);
  const text = check !== null && isSolved(applyMoves(cloneCube(check), best)) ? best.map(moveName).join(' ') : '';
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), text + '\n');
}
