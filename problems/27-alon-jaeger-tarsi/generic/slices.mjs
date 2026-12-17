// Direct enumeration of all admissible choices in the slice proof for the indicated groups.
// Run with Node.js. A mandatory label has a private point by construction.
function coverBranches(dims) {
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
  const maximal = H.filter(
    (h, i) => H.indexOf(h) === i && !H.some((g) => g !== h && (h & g) === h),
  );
  const labels = H.map((h, i) => {
    let out = [];
    for (let k = 0; k < C.length; k++)
      if (
        h !== H[k] &&
        maximal.includes(H[k]) &&
        (h & H[k]) === h &&
        (C[i] & C[k]) === C[i]
      )
        out.push(k);
    return out;
  });
  const tr = Array.from({ length: F + 1 }, () => null);
  for (const h of [F, ...H])
    if (!tr[h]) {
      tr[h] = new Uint16Array(n);
      for (let i = 0; i < n; i++)
        for (let j = 0; j < n; j++) if ((1 << j) & h) tr[h][i] |= plus[i][j];
    }
  let enlargementCount = 0,
    redundant = 0,
    firstSubcovers = 0,
    slices = 0,
    depth = 0;
  function bound(a) {
    return Math.max(2 ** (a - 1), 3 ** (a - 2));
  }
  function subcover(update, m, available, V, B, mandatory, replacement = -1) {
    let subsets = available & ~(1 << mandatory);
    for (let extra = subsets; extra; extra = (extra - 1) & subsets) {
      let K = replacement === -1 ? chosen[mandatory] : replacement;
      let covered = C[K],
        D = B & H[K],
        valid = true;
      for (let S = extra; S; S &= S - 1) {
        let ix = 31 - Math.clz32(S & -S),
          l = chosen[ix];
        if (!(C[l] & V & ~covered)) {
          valid = false;
          break;
        }
        covered |= C[l];
        D &= H[l];
      }
      if (!valid || V & ~covered) continue;
      for (let S = extra; S; S &= S - 1) {
        let ix = 31 - Math.clz32(S & -S),
          own = C[chosen[ix]] & V & ~C[K];
        for (let P = extra & ~(1 << ix); P; P &= P - 1)
          own &= ~C[chosen[31 - Math.clz32(P & -P)]];
        if (!own) {
          valid = false;
          break;
        }
      }
      if (!valid) continue;
      let a = count[extra] + 1;
      if (count[B] / count[D] > bound(a)) throw Error("invalid subcover bound");
      update(extra | (1 << mandatory), D, a);
    }
  }
  function branch(m, I) {
    const universe = (1 << m) - 1;
    function next(B, A, stages, b) {
      if (B === I) {
        if (b > bound(m) || (m >= 4 && b === bound(m)))
          throw Error("bad factors");
        if (stages > depth) depth = stages;
        return;
      }
      let choices = 0;
      for (let l = 0; l < m; l++)
        if (B & ~H[chosen[l]]) {
          if (!((A >> l) & 1)) throw Error("already marked");
          choices++;
          let privs = priv[m][l];
          for (; privs; privs &= privs - 1) {
            let y = 31 - Math.clz32(privs & -privs),
              V = tr[B][y],
              found = 0;
            for (let j = 0; j < m; j++)
              if (!((A >> j) & 1) && V & C[chosen[j]])
                throw Error("marked coset meets slice");
            subcover(
              (M, D, a) => {
                ++slices;
                found++;
                if (a >= m || a < 2 || D === B) throw Error("slice size");
                next(D, A & ~M, stages + 1, b * bound(a));
              },
              m,
              A,
              V,
              B,
              l,
            );
            if (!found) throw Error("missed slice");
          }
        }
      if (!choices) throw Error("lost choice");
    }
    for (let i = 0; i < m; i++)
      for (let z of labels[chosen[i]]) {
        enlargementCount++;
        let red = false;
        for (let j = 0; j < m; j++)
          if (j !== i && !(priv[m][j] & ~C[z])) red = true;
        if (!red) continue;
        redundant++;
        let found = 0;
        subcover(
          (M, D, a) => {
            firstSubcovers++;
            found++;
            if (a >= m || a < 2) throw Error("enlarged size");
            next(D, (universe & ~M) | (1 << i), 0, bound(a));
          },
          m,
          universe,
          F,
          F,
          i,
          z,
        );
        if (!found) throw Error("missed base");
      }
  }
  function dfs(S, I, m) {
    if (S === F) {
      const index = n / count[I],
        u = Math.max(2 ** (m - 1), 3 ** (m - 2));
      if (index > u || (m >= 5 && index === u)) throw Error("bound");
      if (index === u && m >= 3) sharp++;
      nc++;
      bySize[m]++;
      if (m >= 3) branch(m, I);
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
  return {
    dims,
    cosets: C.length,
    covers: nc,
    sharp,
    deletions,
    bySize,
    enlargementCount,
    redundant,
    firstSubcovers,
    slices,
    depth,
  };
}

const groups = [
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
const totals = {
  covers: 0,
  sharp: 0,
  deletions: 0,
  enlargementCount: 0,
  redundant: 0,
  firstSubcovers: 0,
  slices: 0,
};
for (let g of groups) {
  let r = coverBranches(g);
  for (let k in totals) totals[k] += r[k];
}
console.log(totals);
