/**
 * Independent replay of star.md. Adapted from a fresh review of the
 * certificate. No imports from the primary checkers. The knot evaluation
 * is a high-precision consistency check, not an interval proof of (1).
 * Run with Node.js 20+.
 */
import { readFileSync } from "node:fs";
import assert from "node:assert/strict";

const read = name => readFileSync(new URL(name, import.meta.url), "utf8");
const data = JSON.parse(read("wall.json").replace(/(-?\d{15,})/g, '"$1"'));
const report = JSON.parse(read("stars.json"));
const U = 10n ** 12n, D = 10n ** 48n, W = 923677691688n, T = 257146337891n;
const yStep = 12500000n, xStep = 25000000n;
assert.equal(data.split, "257146337891/1000000000000");
assert.equal(data.halfwidth, "18473553833777/20000000000000");

function root(n) {
  assert(n >= 0n);
  if (n === 0n) return 0n;
  let x = 10n ** BigInt(Math.ceil(n.toString().length / 2));
  for (;;) {
    const y = (x + n / x) / 2n;
    if (y >= x) return x;
    x = y;
  }
}
function sincos(x) {
  let a = D, b = x, c = D, s = x;
  for (let j = 1n; j <= 15n; ++j) {
    a = -a * x * x / (D * D * 2n * j * (2n * j - 1n));
    b = -b * x * x / (D * D * 2n * j * (2n * j + 1n));
    c += a;
    s += b;
  }
  return [c, s];
}
let gap = D;
const knots = data.slopes.map((panel, i) => panel.map((u, j) => {
  const t = (i ? T : U / 4n) * D / U +
      ((i ? 3n * U / 8n - T : T - U / 4n) * D / U) * BigInt(j) / BigInt(panel.length - 1);
  const [c, s] = sincos(BigInt(u) * D / BigInt(data.scale));
  const v = root(D * D - t * t);
  let ca = (v * c + t * s) / D;
  if (!i) {
    const sa = (t * c - v * s) / D, h = D / 2n - t;
    ca = root((D * D + ca * root(D * D - h * h) - sa * h) / 2n);
  }
  const m = ca % (D / U);
  gap = [m, D / U - m, gap].reduce((x, y) => x < y ? x : y);
  return ca * U / D;
}));
assert(gap > 10n ** 15n);

function piece(i) {
  if (BigInt(i) * yStep <= T - U / 4n) return 0;
  if (i <= 10000) return 1;
  return BigInt(i) * yStep <= U / 2n - T ? 2 : 3;
}
function wall(i, p) {
  const t = BigInt(Math.min(i + 20000, 40000 - i)) * yStep, j = +(p === 1 || p === 2);
  const grid = knots[j], a = j ? T : U / 4n, b = j ? 3n * U / 8n : T;
  const z = BigInt(grid.length - 1) * (t - a);
  const k = Math.min(grid.length - 2, Number(z / (b - a)));
  const frac = z - BigInt(k) * (b - a);
  const v = (grid[k] * (b - a - frac) + grid[k + 1] * frac) / (b - a);
  return Number(p < 2 ? 2n * W - v : v);
}
const bounds = Array.from({length: 20000}, (_, i) => {
  const p = piece(i);
  if (p !== piece(i + 1)) return null;
  const lo = wall(i, p) - 10000, hi = wall(i + 1, p) + 10000;
  assert(lo <= hi);
  return [lo, hi];
});

// Sweep the corner boxes left to right, retiring each angular contribution.
function cornerHistogram() {
  const Q = [], rates = [];
  for (let i = 0; i <= 40960; ++i) {
    const q = root(U * U - BigInt(i) ** 2n * yStep ** 2n);
    Q.push(Number(q));
    rates.push(U * U / (q + 1n));
  }
  const hist = new Int32Array(10000);
  for (let y = 4; y <= 960; y += 4) {
    const end = Array(201).fill(0n);
    let start = 0n;
    for (let i = 20000; i < 40000; ++i) {
      const b = bounds[39999 - i];
      if (!b) continue;
      const m = Math.min(200, Math.floor((b[0] - Q[i - y] - 1) / Number(xStep)));
      const n = Math.min(200, Math.floor((Q[i + y + 1] - b[1]) / Number(xStep)));
      if (m > 0) { start += rates[i - y]; end[m] += rates[i - y]; }
      if (n > 0) { start += rates[i]; end[n] += rates[i]; }
    }
    for (let x = 1; x <= 200; ++x) {
      const index = Number(start * 100000n * 1000000n / (80000n * U * 6283186n));
      assert(index >= 0 && index < hist.length);
      hist[index]++;
      start -= end[x];
    }
    assert.equal(start, 0n);
  }
  assert.equal(hist.reduce((x, y) => x + y), 48000);
  assert.equal(hist.filter(x => x > 0).length, report.corner_bins);
  return hist.slice(0, hist.findLastIndex(x => x > 0) + 1);
}
function asin(t) {
  assert(t >= 0n && t <= 560000000000n);
  const ratio = t * t / U;
  let term = t, sum = t;
  for (let j = 1n; j <= 21n; ++j) {
    term = term * ratio * (2n * j - 1n) ** 2n / (U * 2n * j * (2n * j + 1n));
    sum += term;
  }
  return [Number(sum / 1000000n), Number((sum + 1000255n) / 1000000n)];
}
function movingArcs() {
  const A = [], B = [], N = 280000;
  for (let x = 34400; x <= 39200; ++x) {
    const t = BigInt(x) * xStep, q = root(U * U - t * t), z = W * 2n - t;
    A[x] = [asin(q)[0], asin(q + 1n)[1]];
    B[x] = [asin(root(U * U - (z + 2n) ** 2n))[0], asin(root(U * U - z * z) + 1n)[1]];
  }
  const caps = [6, 12, 18, 24, 32, 45, 60, 80, 120, 200, 400];
  const curves = caps.map(cap => ({
    cap, budget: cap * 86400000, mass: 0, boxes: 0, diff: new Int32Array(2 * N + 1)
  }));
  const angles = Array.from({length: 44001}, (_, i) => asin(BigInt(i) * yStep));
  for (let j = 480; j < 20000; ++j) {
    if (!bounds[j]) continue;
    const xend = Math.floor(bounds[j][0] / Number(xStep));
    assert(xend <= 39200 && xend - 320 >= 34400);
    const M = angles[40000-j-1][0], H = angles[40000-j][1];
    const K = angles[20000+j][0], V = angles[20001+j][1];
    const s = angles[20000-j][1], t = angles[Math.min(44000, 40000+j)][0];
    for (const curve of curves) curve.left = curve.budget;
    for (let x = xend; x > xend-320; --x) {
      const a = A[x][0], aa = A[x-1][1], b = B[x-1][0], bb = B[x][1];
      let i, I, r, R;
      if (aa < M && b >= s && bb <= K) {
        i = -M; I = -aa; r = -V; R = -b;
      } else if (b > V && a >= H && aa <= t) {
        i = -b; I = -V; r = -aa; R = -M;
      } else continue;
      assert(I > i && R > r);
      if (r - I < -N || R - i > N) continue;
      const price = (I - i) * (R - r);
      for (const curve of curves) {
        if (curve.left < price) continue;
        curve.left -= price;
        curve.boxes++;
        curve.mass += I - i;
        const d = curve.diff;
        d[r-I+N]++; d[R-i+N]++; d[R-I+N]--; d[r-i+N]--;
      }
    }
  }
  // Sweep the actual signed difference first, then add the reflections.
  const result = [];
  for (const curve of curves) {
    const vals = new Float64Array(2 * N + 1);
    let slope = 0, value = 0;
    for (let k = 0; k <= 2 * N; ++k) {
      vals[k] = value;
      assert(value >= 0 && Number.isSafeInteger(value));
      slope += curve.diff[k];
      value += slope;
    }
    assert(slope === 0 && value === 0);
    let peak = 0, at = 0;
    for (let i = 0; i <= N; ++i) {
      const v = vals[N+i] + vals[N-i];
      if (v >= peak) { peak = v; at = i; }
    }
    result.push([curve.cap, curve.boxes, curve.mass, peak, at]);
  }
  assert.deepEqual(result, report.seam);
  return result;
}

const freq = cornerHistogram(), seams = movingArcs();
const width = 92367769168885n, base = 10n ** 14n, precision = 10n ** 15n;
let best = Infinity, arg = [], checks = 0, cut = 0, minima = 0;
for (let d = 1; d <= 180; ++d) {
  const maxk = d === 180 ? 0 : Math.floor(d * d / 4);
  const baseline = Int32Array.from(freq, (_, u) => Math.max(0, d * d * u - 100000 * d));
  for (let k = 0; k <= maxk; ++k) {
    if (d < 180) checks++;
    let mass = 0;
    for (let u = 1; u < freq.length; ++u)
      mass += freq[u] * Math.max(baseline[u], 4 * k * u - 36500 * d);
    assert(Number.isSafeInteger(mass));
    const near = Number(BigInt(mass) * 4n * base * precision /
                        (BigInt(d*d) * 100000n * width * 40000n * 20000n));
    let raw = 0;
    for (const [,, n, p] of seams) raw = Math.max(raw, d*n - k*p);
    if (d === 180) { raw = 0; cut = near; }
    const far = Number(2n * BigInt(raw) * base * precision /
                       (BigInt(d) * width * 40000n * 80000n * 3141593n));
    const score = near + far;
    if (score < best) {
      best = score; minima = 1; arg = [d, k, near, far];
    } else if (score === best) minima++;
  }
}
const num = 40771451705n - 10n * BigInt(best), den = 10n ** 16n, edges = den / num;
assert.deepEqual(arg, Object.values(report.worst_case));
assert.equal(best, report.star_credit);
assert.equal(minima, 1);
assert.equal(checks, report.degree_edge_checks);
assert.equal(cut, report.cutoff[1]);
assert.equal(Number(edges), report.edges);
assert(den > edges * num && den < (edges + 1n) * num);
console.log(JSON.stringify({best, arg, minima, cut, checks, edges: Number(edges),
  slackNumerator: String(den - num*edges), slackDenominator: String(den)}));
