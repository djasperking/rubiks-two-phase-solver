// Rubik's Cube solver: Kociemba two-phase search over 6 views (3 axes x inverse), node-budgeted so output is deterministic.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const BUDGET = 3e7; // search nodes per cube: fixed, so two runs write the same bytes
const T0 = Date.now();

type C = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const id = (): C => ({ cp: [0, 1, 2, 3, 4, 5, 6, 7], co: Array(8).fill(0), ep: [...Array(12).keys()], eo: Array(12).fill(0) });
const mul = (a: C, b: C): C => ({
  cp: b.cp.map((p) => a.cp[p]),
  co: b.cp.map((p, i) => (a.co[p] + b.co[i]) % 3),
  ep: b.ep.map((p) => a.ep[p]),
  eo: b.ep.map((p, i) => (a.eo[p] + b.eo[i]) % 2),
});
const inv = (a: C): C => {
  const r = id();
  a.cp.forEach((p, i) => { r.cp[p] = i; r.co[p] = (3 - a.co[i]) % 3; });
  a.ep.forEach((p, i) => { r.ep[p] = i; r.eo[p] = a.eo[i]; });
  return r;
};
const B: C[] = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: Array(12).fill(0) },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: Array(12).fill(0) },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: Array(12).fill(0) },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: Array(12).fill(0) },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const M: C[] = [];
for (const b of B) { let c = b; for (let k = 0; k < 3; k++) { M.push(c); c = mul(c, b); } }
const S: C = { cp: [0, 4, 5, 1, 3, 7, 6, 2], co: [1, 2, 1, 2, 2, 1, 2, 1], ep: [1, 8, 5, 9, 3, 11, 7, 10, 0, 4, 6, 2], eo: [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] };
const Si = inv(S);
const key = (c: C) => c.cp.join() + c.co.join() + c.ep.join() + c.eo.join();
// move m in rotated frame corresponds to moveMap[m] in original frame: S m S^-1
const mk = M.map(key);
const moveMap = M.map((m) => mk.indexOf(key(mul(mul(S, m), Si))));
if (moveMap.includes(-1)) throw new Error('bad S');

// coordinates
const twist = (c: C) => c.co.slice(0, 7).reduce((a, x) => a * 3 + x, 0);
const flip = (c: C) => c.eo.slice(0, 11).reduce((a, x) => a * 2 + x, 0);
const Cn = (n: number, k: number) => { let r = 1; for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1); return k < 0 || k > n ? 0 : Math.round(r); };
const slice = (c: C) => { let a = 0, x = 0; for (let j = 11; j >= 0; j--) if (c.ep[j] >= 8) { a += Cn(11 - j, x + 1); x++; } return a; };
const lehmer = (p: number[]) => { let r = 0; for (let i = 0; i < p.length; i++) { let s = 0; for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) s++; r = r * (p.length - i) + s; } return r; };
const cperm = (c: C) => lehmer(c.cp);
const eperm = (c: C) => lehmer(c.ep.slice(0, 8));
const sperm = (c: C) => lehmer(c.ep.slice(8).map((x) => x - 8));

const ALL = [...Array(18).keys()];
const G1 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const ISG1 = ALL.map((m) => G1.includes(m));
function moveTable(N: number, f: (c: C) => number, ms: number[]) {
  const t = new Int32Array(N * 18).fill(-1);
  const seen = new Uint8Array(N); const q: C[] = [id()]; seen[f(q[0])] = 1;
  for (let h = 0; h < q.length; h++) {
    const c = q[h], k = f(c);
    for (const m of ms) { const d = mul(c, M[m]), j = f(d); t[k * 18 + m] = j; if (!seen[j]) { seen[j] = 1; q.push(d); } }
  }
  return t;
}
function prune(Na: number, Nb: number, ta: Int32Array, tb: Int32Array, ms: number[]) {
  const P = new Int8Array(Na * Nb).fill(-1); P[0] = 0;
  for (let d = 0, n = 1; n < Na * Nb; d++) {
    let added = 0;
    for (let i = 0; i < Na * Nb; i++) if (P[i] === d) {
      const a = (i / Nb) | 0, b = i % Nb;
      for (const m of ms) { const j = ta[a * 18 + m] * Nb + tb[b * 18 + m]; if (P[j] < 0) { P[j] = d + 1; added++; } }
    }
    n += added; if (!added) break;
  }
  return P;
}
const TW = moveTable(2187, twist, ALL), FL = moveTable(2048, flip, ALL), SL = moveTable(495, slice, ALL);
const CP = moveTable(40320, cperm, G1), EP = moveTable(40320, eperm, G1), SP = moveTable(24, sperm, G1);
const PTS = prune(2187, 495, TW, SL, ALL), PFS = prune(2048, 495, FL, SL, ALL), PTF = prune(2187, 2048, TW, FL, ALL);
const PCS = prune(40320, 24, CP, SP, G1), PES = prune(40320, 24, EP, SP, G1);
console.error('init', Date.now() - T0, 'ms');

const NAMES = ALL.map((m) => 'URFDLB'[(m / 3) | 0] + ['', '2', "'"][m % 3]);
const skip = (f: number, l: number) => f === l || f === l - 3; // same face, or opposite in wrong order

function solveCube(cube: C): number[] {
  // build the 6 views
  const views: { c: C; r: number; inv: boolean }[] = [];
  let rc = cube;
  for (let r = 0; r < 3; r++) {
    views.push({ c: rc, r, inv: false }, { c: inv(rc), r, inv: true });
    rc = mul(mul(Si, rc), S);
  }
  let best: number[] | null = null, bestLen = 23, nodes = 0;
  const path = new Int32Array(30);
  let cur: (typeof views)[0];

  function phase2(cp: number, ep: number, sp: number, togo: number, last: number, depth: number): boolean {
    nodes++;
    const h = Math.max(PCS[cp * 24 + sp], PES[ep * 24 + sp]);
    if (h > togo) return false;
    if (h === 0) { record(depth); return true; }
    for (const m of G1) {
      const f = (m / 3) | 0;
      if (last >= 0 && skip(f, last)) continue;
      path[depth] = m;
      if (phase2(CP[cp * 18 + m], EP[ep * 18 + m], SP[sp * 18 + m], togo - 1, f, depth + 1)) return true;
    }
    return false;
  }
  function record(len: number) {
    // map path in view frame back to original moves
    let mv = Array.from(path.slice(0, len));
    for (let r = 0; r < cur.r; r++) mv = mv.map((m) => moveMap[m]);
    if (cur.inv) mv = mv.reverse().map((m) => (m - (m % 3)) + (2 - (m % 3)));
    best = mv; bestLen = len;
  }
  function phase1(tw: number, fl: number, sl: number, togo: number, last: number, depth: number) {
    if (nodes > BUDGET) return;
    nodes++;
    const h = Math.max(PTS[tw * 495 + sl], PFS[fl * 495 + sl], PTF[tw * 2048 + fl]);
    if (h > togo) return;
    if (togo === 0) {
      // reached G1 at exactly this depth; last move must not be a G1 move unless depth 0
      if (depth > 0) { const lm = path[depth - 1]; if (ISG1[lm]) return; }
      // replay to get phase2 coords
      let c = cur.c; for (let i = 0; i < depth; i++) c = mul(c, M[path[i]]);
      const lim = bestLen - 1 - depth;
      for (let t = 0; t <= lim; t++) if (phase2(cperm(c), eperm(c), sperm(c), t, last, depth)) break;
      return;
    }
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0;
      if (last >= 0 && skip(f, last)) continue;
      path[depth] = m;
      phase1(TW[tw * 18 + m], FL[fl * 18 + m], SL[sl * 18 + m], togo - 1, f, depth + 1);
    }
  }
  for (let d = 0; d < bestLen && nodes <= BUDGET && bestLen > 14; d++) {
    for (const v of views) {
      cur = v;
      phase1(twist(v.c), flip(v.c), slice(v.c), d, -1, 0);
      if (nodes > BUDGET || bestLen <= 14) break;
    }
  }
  return best ?? [];
}

function fromFacelets(s: string): C {
  const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
  const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
  const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'], EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
  const c = id();
  CF.forEach((f, i) => {
    let o = 0; while (s[f[o]] !== 'U' && s[f[o]] !== 'D') o++;
    const a = s[f[(o + 1) % 3]], b = s[f[(o + 2) % 3]];
    c.cp[i] = CC.findIndex((n) => n[1] === a && n[2] === b); c.co[i] = o;
  });
  EF.forEach((f, i) => {
    const e = EC.indexOf(s[f[0]] + s[f[1]]);
    if (e >= 0) { c.ep[i] = e; c.eo[i] = 0; } else { c.ep[i] = EC.indexOf(s[f[1]] + s[f[0]]); c.eo[i] = 1; }
  });
  return c;
}

for (const iid of readdirSync(I).sort()) {
  const t = Date.now();
  const c = fromFacelets(readFileSync(join(I, iid, 'cube.txt'), 'utf8').trim());
  const sol = solveCube(c);
  mkdirSync(join(O, iid), { recursive: true });
  writeFileSync(join(O, iid, 'solution.txt'), sol.map((m) => NAMES[m]).join(' ') + '\n');
  console.error(iid, sol.length, Date.now() - t, 'ms');
}
console.error('total', Date.now() - T0, 'ms');
