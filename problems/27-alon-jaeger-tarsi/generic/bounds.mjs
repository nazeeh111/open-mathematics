// Run with Node.js. The floating point tests are diagnostics only.
function covers(dims) {
  const n = dims.reduce((a, b) => a * b, 1),
    F = (1 << n) - 1;
  let count = new Uint8Array(F + 1);
  for (let x = 1; x <= F; x++) count[x] = 1 + count[x & (x - 1)];
  const plus = Array.from({ length: n }, (_, x) =>
    Array.from({ length: n }, (_, y) => {
      let p = 1,
        s = 0;
      for (let q of dims) {
        s += p * ((Math.floor(x / p) + Math.floor(y / p)) % q);
        p *= q;
      }
      return 1 << s;
    }),
  );
  let H = [],
    C = [],
    which = Array.from({ length: n }, () => []);
  for (let h = 1; h < F; h += 2) {
    if (n % count[h]) continue;
    let c = [],
      left = F;
    for (let i = 0; i < n; i++)
      if ((1 << i) & left) {
        let S = 0;
        for (let j = 0; j < n; j++) if ((h >> j) & 1) S |= plus[i][j];
        if ((left & S) !== S) {
          left = -1;
          break;
        }
        left ^= S;
        c.push(S);
      }
    if (left !== 0) continue;
    // Confirm closure independently before including a coset family.
    let ok = true;
    for (let i = 0; i < n; i++)
      if ((h >> i) & 1)
        for (let j = 0; j < n; j++)
          if ((h >> j) & 1) if (!(plus[i][j] & h)) ok = false;
    if (!ok) continue;
    for (let x of c) {
      for (let i = 0; i < n; i++) if ((x >> i) & 1) which[i].push(C.length);
      C.push(x);
      H.push(h);
    }
  }
  const priv = Array.from({ length: n + 1 }, () => new Uint16Array(n)),
    chosen = new Uint8Array(n),
    forbidden = new Uint8Array(C.length);
  let nc = 0,
    sharp = 0,
    deletions = 0,
    bySize = new Array(n + 1).fill(0);
  function dfs(S, I, m) {
    if (S === F) {
      const index = n / count[I],
        u = Math.max(2 ** (m - 1), 3 ** (m - 2));
      if (index > u || (m >= 5 && index === u)) throw Error("bound");
      if (index === u && m >= 3) sharp++;
      nc++;
      bySize[m]++;
      for (let i = 0; i < m; i++) {
        let h = F;
        for (let j = 0; j < m; j++) if (i !== j) h &= H[chosen[j]];
        if (h !== I) throw Error("intersection");
        deletions++;
      }
      return;
    }
    let x = F ^ S,
      i = 31 - Math.clz32(x & -x),
      W = which[i];
    for (let q of W) {
      if (forbidden[q]) continue;
      forbidden[q] = m + 1;
      let good = true;
      for (let j = 0; j < m; j++)
        if (!(priv[m + 1][j] = priv[m][j] & ~C[q])) {
          good = false;
          break;
        }
      if (!good) continue;
      priv[m + 1][m] = C[q] & ~S;
      chosen[m] = q;
      dfs(S | C[q], I & H[q], m + 1);
    }
    for (let q of W) if (forbidden[q] === m + 1) forbidden[q] = 0;
  }
  dfs(0, F, 0);
  return { dims, cosets: C.length, covers: nc, sharp, deletions, bySize };
}

function twoSlices() {
  let all = Array.from({ length: 16 }, (_, i) => i),
    mask = (pred) => all.reduce((m, x) => (pred(x) ? m | (1 << x) : m), 0),
    U = 65535;
  // In F2^4 use coordinates x,y,z,w corresponding to bits 0,1,2,3.
  const E = [
    [5, 0],
    [3, 1],
    [3, 3],
    [7, 4],
    [15, 6],
    [15, 14],
  ].map(([h, t]) => ({
    C: mask((v) => (v & h) === t),
    H: mask((v) => !(v & h)),
  }));
  const enlarged = { C: mask((v) => !(v & 1)), H: mask((v) => !(v & 1)) };
  const sizes = (m) => all.filter((x) => (m >> x) & 1).length;
  function stage(B, y, L) {
    const V = mask((v) => (B >> (v ^ y)) & 1);
    let inter = B;
    for (let e of L) {
      let own = V & e.C;
      for (let q of L) if (q !== e) own &= ~q.C;
      if (!own) throw Error("no private point");
      inter &= e.H;
    }
    if (V & ~L.reduce((s, e) => s | e.C, 0)) throw Error("not covered");
    return inter;
  }
  let H = stage(U, 0, E),
    B = stage(U, 0, [enlarged, E[1], E[2]]);
  let C = stage(B, 0, [E[0], E[3]]);
  let D = stage(C, 6, [E[4], E[5]]);
  if (H !== D || sizes(B) !== 4 || sizes(C) !== 2 || sizes(H) !== 1)
    throw Error("wrong intersection");
  return [U, B, C, D].map(sizes);
}

function pairedTest() {
  const sq = (x) => x * x,
    idx = (p) => Array.from({ length: (p - 1) / 2 }, (_, j) => j + 1);
  const metrics = [];
  for (let p of [5, 7, 11]) {
    const odd = p === 7 ? 2 : 3,
      A = idx(p),
      cc = (a) => Math.cos((2 * Math.PI * a) / p),
      ss = (a) => Math.sin((2 * Math.PI * a) / p);
    let w = {},
      v = {},
      minor,
      upper;
    if (p === 5) {
      const t = 0.1;
      v = { 1: [t, 1], "-1": [1, t], 2: [1, 0], "-2": [0, 1] };
      w = {
        1: ss(2) / ss(1),
        "-1": ss(2) / ss(1),
        2: 1 - t * t,
        "-2": 1 - t * t,
      };
      minor = Math.abs(ss(1) * ss(2) ** 2 * t);
      upper = cc(1) * w[1] * (1 + t) ** 2 + cc(2) * w[2];
    } else {
      const a0 = p === 7 ? 1 : 2,
        delta = 0.001,
        masses =
          p === 7
            ? [0, 1, delta, 1 + delta]
            : [0, delta, 1, delta, delta, 1 - delta];
      const y = (a) => (ss(a) * Math.sqrt(masses[a])) / Math.abs(cc(a));
      let u = {};
      if (a0 === 2) u[1] = [0, 0, 0];
      let neg = A.slice(a0);
      u[a0] = neg.map((a) => -y(a) / y(a0));
      for (let a of neg) u[a] = neg.map((x) => +(x === a));
      minor = neg.reduce(
        (m, a) => (m * ss(a)) / Math.sqrt(masses[a]),
        a0 === 1 ? 1 : cc(1),
      );
      upper = 2 * (u[a0].reduce((s, y) => s + y * y, 0) - 1);
      if (p === 7) upper = Math.max(-4 * delta, upper);
      for (let a of A) {
        let ua = u[a].map((x) => x / Math.sqrt(masses[a]));
        v[a] = ua.concat(1);
        v[-a] = ua.concat(-1);
        w[a] = w[-a] = masses[a] / Math.abs(cc(a));
      }
    }
    let d = v[1].length,
      err = 0;
    const compute = (b) =>
      Array.from({ length: d }, (_, i) =>
        Array.from({ length: d }, (_, j) => {
          let re = 0,
            im = 0;
          for (let a of A)
            for (let sign of [-1, 1]) {
              let h = sign * a,
                x = (((h * b) % p) + p) % p;
              if (x > p / 2) x -= p;
              let vs =
                p === 5
                  ? v[x]
                  : v[Math.abs(x)].map(
                      (u, k) => u * (k === d - 1 ? sign : Math.sign(h * x)),
                    );
              let y = w[x] * vs[i] * vs[j];
              re += y * cc(b * h);
              im += y * ss(b * h);
            }
          return [re, im];
        }),
      );
    const base = compute(1);
    for (let b = 1; b < p; ++b) {
      let cur = compute(b);
      for (let i = 0; i < d; ++i)
        for (let j = 0; j < d; ++j) {
          err = Math.max(
            err,
            Math.abs(cur[i][j][0] - base[i][j][0]),
            Math.abs(cur[i][j][1]),
          );
          if (p === 11 && (i === d - 1 || j === d - 1))
            err = Math.max(err, Math.abs(cur[i][j][0]));
        }
    }
    if (!(
      minor > 0.001 &&
      upper < -0.001 &&
      err < 1e-10 &&
      Object.values(w).every((x) => x > 0)
    ))
      throw new Error(p + " fails");
    metrics.push({ p, upper, minor, err });
  }
  return metrics;
}

function checkRank(args = {}) {
  const mod = 1009,
    normals = [
      [0, 1],
      [1, 0],
      [1, 1],
      [1, 2],
      [1, 3],
      [1, 4],
    ];
  let seed = 37;
  function sample() {
    seed = (seed * 48271) % 2147483647;
    return seed % mod;
  }
  let B = normals.map(() =>
    Array.from({ length: 5 }, (_, a) =>
      a
        ? [[sample(), sample()]]
        : [
            [1, 0],
            [0, 1],
          ],
    ),
  );
  let tensors = (u, v) => u.flatMap((x) => v.map((y) => (x * y) % mod));
  let result = {};
  for (let omit of [2, 3, 4]) {
    let tests = 0,
      failed = 0,
      min = 1e9;
    for (let mask = 1; mask < 64; ++mask) {
      let I = normals.map((_, i) => i).filter((i) => (mask >> i) & 1);
      if (I.length !== 6 - omit) continue;
      const D = 1 << I.length;
      let basis = Array.from({ length: 25 }, () => Array(D).fill(null));
      function rec(k, x, y, t) {
        if (k === I.length) {
          let cols = basis[5 * (x % 5) + (y % 5)];
          for (let i = 0; i < D; ++i)
            if (t[i]) {
              let c = cols[i];
              if (!c) {
                cols[i] = t;
                break;
              }
              for (let j = D - 1; j >= i; --j)
                t[j] = (c[i] * t[j] - t[i] * c[j]) % mod;
            }
          return;
        }
        let i = I[k];
        for (let a = 0; a < 5; a++)
          for (let v of B[i][a])
            rec(
              k + 1,
              x + a * normals[i][0],
              y + a * normals[i][1],
              tensors(t, v),
            );
      }
      rec(0, 0, 0, [1]);
      for (let cols of basis) {
        let rank = cols.filter(Boolean).length;
        min = Math.min(rank, min);
        tests++;
        if (rank < D) failed++;
      }
    }
    result[omit] = { tests, failed, min };
  }
  if (result[2].failed !== 0)
    throw Error("failed deletion rank " + JSON.stringify(result));
  return result;
}

function moment(p, d, X, b) {
  const k = X.length,
    Y = X.map((a) => (b * a) % p).sort((u, v) => u - v);
  const starts = Y.map((x, i) => (Y[(i + 2 * d - 1) % k] + p - x) % p);
  const first = starts.indexOf(Math.min(...starts));
  const T = Y.map((x, i) => Y[(first + i + 1 - 3 * d + k) % k]);
  const roots = T.map((x) => [
    Math.cos((2 * Math.PI * x) / p),
    Math.sin((2 * Math.PI * x) / p),
  ]);
  const det = (u, v) => u[0] * v[1] - u[1] * v[0],
    solve2 = (u, v, w) => [det(w, v) / det(u, v), det(u, w) / det(u, v)];
  let z = Array.from({ length: d }, (_, i) =>
    Math.cos((Math.PI * (2 * i + 1)) / (2 * d)),
  );
  const R = (i, x) => z.reduce((r, y, j) => (i === j ? r : r * (x - y)), 1);
  let P = Array(k).fill(0),
    h = Array(k).fill(0);
  for (let i = 0; i < d; ++i) {
    let G = T.map((_, j) => j).filter((j) => j % d === i);
    let best = 0,
      U = null,
      weights;
    for (let s of G) {
      let [a, c, e] = G.length === 3 ? G : G.filter((j) => j !== s);
      let W = [
        det(roots[c], roots[e]),
        det(roots[e], roots[a]),
        det(roots[a], roots[c]),
      ];
      if (Math.min(...W) > best) {
        best = Math.min(...W);
        U = [a, c, e];
        weights = W;
      }
    }
    if (!U) throw Error("no triangle " + [p, d, b, i, G]);
    let [a, c, e] = U;
    for (let q = 0; q < 3; ++q) P[U[q]] = weights[q];
    if (G.length === 4) {
      let s = G.find((j) => !U.includes(j)),
        [u, v] = solve2(roots[a], roots[c], roots[s]);
      P[s] = Math.min(
        best / 3,
        P[a] / (2 * (1 + Math.abs(u))),
        P[c] / (2 * (1 + Math.abs(v))),
      );
      P[a] -= P[s] * u;
      P[c] -= P[s] * v;
    }
    let [u, v] = solve2(roots[a], roots[c], [1, 0.37]),
      scale = R(i, z[i]) ** 2;
    h[a] = u / (P[a] * scale);
    h[c] = v / (P[c] * scale);
  }
  let hmax = Math.max(...h.map(Math.abs));
  h = h.map((x) => x / hmax);
  let metrics = {
    min: Infinity,
    minpivot: Infinity,
    residual: 0,
    limitError: 0,
    perturbation: 0,
  };
  for (let eps of [0, 1e-6]) {
    let t = h.map((x, a) => z[a % d] + eps * x),
      M = [];
    for (let j = 0; j < 2 * d - 1; ++j)
      for (let s = 0; s < 2; ++s) {
        M.push(
          t.map(
            (x, a) =>
              roots[a][s] *
              (j < d
                ? R(j, x) / R(j, z[j])
                : h[a] * R(a % d, x) * x ** (j - d)),
          ),
        );
      }
    for (let i = 0; i < k - 1; ++i) {
      let r = i;
      for (let j = i + 1; j < k - 1; ++j)
        if (Math.abs(M[j][i]) > Math.abs(M[r][i])) r = j;
      [M[r], M[i]] = [M[i], M[r]];
      let m = M[i][i];
      metrics.minpivot = Math.min(metrics.minpivot, Math.abs(m));
      if (!(Math.abs(m) > 1e-12)) throw Error("singular " + [p, d, b, i, m]);
      for (let j = i; j < k; ++j) M[i][j] /= m;
      for (let r = 0; r < k - 1; ++r)
        if (r !== i) {
          let l = M[r][i];
          for (let j = i; j < k; ++j) M[r][j] -= l * M[i][j];
        }
    }
    let W = M.map((u) => -P[k - 1] * u[k - 1]).concat(P[k - 1]);
    metrics.min = Math.min(metrics.min, ...W);
    let difference = Math.max(...W.map((w, a) => Math.abs(w - P[a])));
    metrics[eps ? "perturbation" : "limitError"] = difference;
    for (let j = 0; j < 2 * d - 1; ++j)
      for (let s = 0; s < 2; ++s) {
        let q = W.reduce((sum, w, a) => sum + w * roots[a][s] * t[a] ** j, 0);
        metrics.residual = Math.max(metrics.residual, Math.abs(q));
      }
  }
  if (!(
    metrics.residual < 1e-8 &&
    metrics.limitError < 1e-8 &&
    metrics.min > 0
  ))
    throw Error("moments " + JSON.stringify([p, d, b, metrics]));
  return metrics;
}

function checkFour() {
  // F4=F2[T]/(T^2+T+1), vectors packed as consecutive two-bit entries.
  const all = Array.from({ length: 64 }, (_, i) => i),
    nz = all.filter((i) => i & 3 && i & 12 && i & 48);
  const timesT = (x) => ((x & 21) << 1) ^ ((x & 42) >> 1) ^ (x & 42);
  const mult = all.map((x) => [0, x, timesT(x), x ^ timesT(x)]);
  let ok = all.map((u) => {
    let m = 0n;
    for (let y of nz) m |= 1n << BigInt(u ^ y);
    return m;
  });
  let total = 0,
    full = (1n << 64n) - 1n;
  for (let a = 1; a < 64; ++a)
    for (let b = 1; b < 64; ++b)
      if (!mult[a].includes(b)) {
        let sub = new Uint8Array(64);
        for (let x of mult[a]) for (let y of mult[b]) sub[x ^ y] = 1;
        for (let c = 1; c < 64; ++c)
          if (!sub[c]) {
            let U = 0n;
            for (let r of nz) {
              let value =
                mult[a][r & 3] ^ mult[b][(r >> 2) & 3] ^ mult[c][r >> 4];
              U |= ok[value];
              if (U === full) break;
            }
            if (U !== full) throw Error("failed F4 affine avoidance");
            total++;
          }
      }
  if (total !== 181440) throw Error("matrix count");
  return { matrices: total, shiftPairsAfterTranslation: total * 64 };
}

const abelian = [
  [2],
  [3],
  [4],
  [2, 2],
  [5],
  [6],
  [7],
  [8],
  [4, 2],
  [2, 2, 2],
  [9],
  [3, 3],
  [10],
  [11],
  [12],
  [6, 2],
];
const totals = { covers: 0, sharp: 0, deletions: 0 };
for (const f of abelian) {
  let r = covers(f);
  for (let k in totals) totals[k] += r[k];
}
console.log({ totals, stageSizes: twoSlices() });
console.log(pairedTest());
console.log(
  "Ranks mod 1009 by deleted labels, with 3 and 4 deletions included for comparison",
  checkRank(),
);
let metrics = {
  cases: 0,
  minWeight: Infinity,
  maxResidual: 0,
  maxLimitError: 0,
};
for (let [p, d] of [
  [7, 2],
  [11, 3],
  [13, 2],
  [13, 3],
  [17, 4],
  [19, 5],
  [23, 6],
]) {
  let X =
    p === 13 && d === 2
      ? [0, 1, 2, 3, 6, 8, 10]
      : Array.from({ length: 4 * d - 1 }, (_, i) => i);
  for (let b = 1; b < p; b++) {
    let z = moment(p, d, X, b);
    metrics.cases++;
    metrics.minWeight = Math.min(metrics.minWeight, z.min);
    metrics.maxResidual = Math.max(metrics.maxResidual, z.residual);
    metrics.maxLimitError = Math.max(metrics.maxLimitError, z.limitError);
  }
}
console.log(metrics);
console.log(checkFour());
