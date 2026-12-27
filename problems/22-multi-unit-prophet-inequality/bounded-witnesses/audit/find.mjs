// Exact row and column generation for Section 8. Use node find.mjs k n.
// The search uses Bland's simplex rule. No bound on its pivot count is assumed.
function demand(ok, name) {
    if (!ok) throw new Error(name);
}

function dot(u, v) {
    return u.reduce((z, x, i) => z + x * v[i], 0n);
}

// A contains the coverages of the current policies at the current points.
// Both A and K use units of 1/L^s. Maximize K.d subject to A.d <= 1, d >= 0.
// Outputs (D,d,y) represent reward increments d/D and dual weights y/D.
function game(A, K) {
    const m = A.length, n = K.length;
    const rows = A.map(r => [...r, 1n]);
    rows.push([...K.map(x => -x), 0n]);
    const basic = A.map((_, i) => i+n), free = K.map((_, j) => j);
    let D = 1n;
    for (;;) {
        // Each dictionary has a common denominator D.
        let col = -1, row = -1;
        for (let j = 0; j < n; j++) {
            if (rows[m][j] < 0 && (col < 0 || free[j] < free[col])) col = j;
        }
        if (col < 0) break;
        for (let i = 0; i < m; i++) {
            if (rows[i][col] <= 0) continue;
            if (row >= 0) {
                const cmp = rows[i][n]*rows[row][col] - rows[row][n]*rows[i][col];
                if (cmp > 0 || (cmp === 0n && basic[i] > basic[row])) continue;
            }
            row = i;
        }
        demand(row >= 0, 'unbounded game');
        const pivot = rows[row][col];
        for (let i = 0; i <= m; i++) {
            if (i === row) continue;
            const a = rows[i][col];
            for (let j = 0; j <= n; j++) {
                if (j === col) continue;
                const t = pivot*rows[i][j] - a*rows[row][j];
                demand(t % D === 0n, 'inexact pivot');
                rows[i][j] = t / D;
            }
            rows[i][col] = -a;
        }
        rows[row][col] = D;
        D = pivot;
        [basic[row], free[col]] = [free[col], basic[row]];
    }
    const d = Array(n).fill(0n), y = Array(m).fill(0n);
    for (let i = 0; i < m; i++) if (basic[i] < n) d[basic[i]] = rows[i][n];
    for (let j = 0; j < n; j++) if (free[j] >= n) y[free[j]-n] = rows[m][j];
    const total = y.reduce((x,z) => x+z);
    demand(D > 0 && total > 0 && [...d,...y].every(x => x >= 0), 'negative weight');
    demand(dot(d,K) === total, 'dual gap');
    demand(A.every(r => dot(d,r) <= D), 'bad list');
    demand(K.every((x,j) => dot(y,A.map(r => r[j])) >= x*D), 'bad coverage');
    return {D, d, y};
}

function law(points, d, L) {
    const cuts = points.map((a,i) => [a,d[i]]).filter(([,v]) => v > 0)
        .sort(([x],[y]) => x<y ? -1 : 1);
    let end = 0n, value = d.reduce((x,y) => x+y);
    const atoms = [];
    for (const [p,v] of cuts) {
        atoms.push([value, p-end]);
        end = p;
        value -= v;
    }
    if (end < L) atoms.push([0n,L-end]);
    return atoms;
}

function roundLaw(atoms, L, H) {
    const sum = atoms.reduce((s,[x,w]) => s + x*w, 0n);
    const out = [];
    for (const [x,w] of atoms) {
        const v = (L*H*x + sum - 1n) / sum;
        if (out.length && out.at(-1)[0] === v) out.at(-1)[1] += w;
        else out.push([v,w]);
    }
    return out;
}

// Integer Bellman rewards and canonical best responses (skip ties).
function online(k, s, L, atoms) {
    const m = s-k;
    const value = Array(m+1).fill(0n);
    const mean = atoms.reduce((z,[x,w]) => z + x*w, 0n);
    const rates = [];
    for (let j = 1; j <= k; j++) {
        let scale = L**BigInt(j-1);
        value[0] = BigInt(j)*mean*scale;
        for (let b = 1; b <= m; b++) {
            scale *= L;
            const cost = value[b-1] - value[b];
            let mass = 0n, surplus = 0n;
            for (const [x,w] of atoms) {
                if (x*scale <= cost) break;
                mass += w;
                surplus += (x*scale-cost)*w;
            }
            rates.push(mass);
            value[b] = L*value[b-1] + surplus;
        }
    }
    return {value: value[m], rates};
}

// Visit masses are in units of L^(-s). An interior rate is p/L.
// The same routine accepts the policy denominator R in place of L.
function policy(k,s,L,rates) {
    const m = s-k, mass = Array(k*m).fill(0n);
    mass[mass.length-1] = L**BigInt(s);
    let forced = 0n;
    for (let j = k; j >= 1; j--) {
        for (let b = m; b >= 1; b--) {
            const i = (j-1)*m + b-1, w = mass[i]/L, p = rates[i];
            demand(w*L === mass[i] && 0n <= p && p <= L, 'transition');
            if (j > 1) mass[i-m] += w*p;
            if (b > 1) mass[i-1] += w*(L-p);
            else forced += BigInt(j)*w*(L-p);
        }
    }
    function cover(q) {
        return (forced*q + mass.reduce((sum,x,i) => sum + x*(q<rates[i] ? q : rates[i]),0n))/L;
    }
    return {mass,forced,rates,cover};
}

// K(q/L) times L^s, by successive binomial coefficients.
function benchmark(k,s,L) {
    let b = 1n;
    const c = [];
    for (let j = 0; j <= s; j++) {
        c.push(BigInt(Math.min(k,j))*b);
        b = b*BigInt(s-j)/BigInt(j+1);
    }
    return q => {
        let a = 1n, v = 0n;
        for (const w of c) {
            v = v*(L-q) + w*a;
            a *= q;
        }
        return v;
    };
}

// Worst violation of the coverage constraint for the mixed policy.
// The coverage is affine between knots. Subtracting D*K gives a
// convex sequence on each interval, so binary search suffices.
function separate(P, y, D, K, L) {
    const pts = new Map([[L,0n]]);
    let slope = 0n, base = 0n;
    P.forEach(({mass,forced,rates},i) => {
        if (!y[i]) return;
        slope += forced*y[i];
        rates.forEach((p,j) => {
            if (!p || !mass[j]) return;
            const z = y[i]*mass[j];
            slope += z;
            pts.set(p,(pts.get(p) || 0n) + z);
        });
    });
    let where = null, gap = 0n, start = 1n;
    for (const end of [...pts.keys()].sort((a,b) => a<b ? -1 : 1)) {
        const f = q => (base+slope*q)/L - D*K(q);
        let lo = start, hi = end;
        while (lo < hi) {
            const mid = (lo+hi)/2n;
            if (f(mid) <= f(mid+1n)) hi = mid;
            else lo = mid+1n;
        }
        const z = f(lo);
        if (z < gap) { gap = z; where = lo; }
        start = end+1n;
        slope -= pts.get(end);
        base += pts.get(end)*end;
    }
    return where;
}

function rounded(P,y,L,R) {
    return P[0].rates.map((_,i) => {
        const sum = dot(y,P.map(p => p.mass[i]))*L;
        if (!sum) return 0n;
        const good = dot(y,P.map(p => p.mass[i]*p.rates[i]));
        return ((R-1n)*good + sum-1n)/sum;
    });
}

// Extract the smallest C/K on the grid after rounding. On each
// segment C is affine. The sign of the forward difference of C/K
// is the sign of slope*K - C*diff(K), which increases weakly.
function guarantee(k,s,L,R,rates) {
    if (k === s) return [1n,1n];
    const K = benchmark(k,s,L);
    const {mass,forced} = policy(k,s,R,rates);
    const pts = new Map([[L,[0n,0n]]]);
    let base = 0n, slope = forced*R;
    rates.forEach((p,i) => {
        if (!p || !mass[i]) return;
        slope += mass[i]*R;
        const at = p*L/R;
        const [old, cut] = pts.get(at) || [0n,0n];
        pts.set(at, [old+mass[i],cut+mass[i]*p*L]);
    });
    let start = 1n, a = 0n, b = 0n;
    for (const end of [...pts.keys()].sort((x,y) => x<y ? -1 : 1)) {
        let lo = start, hi = end;
        if (hi >= lo) {
            while (lo < hi) {
                const j = (lo+hi)/2n;
                if ((base+slope*j)*K(j+1n) <= (base+slope*(j+1n))*K(j)) hi = j;
                else lo = j+1n;
            }
            const z = base+slope*lo, w = K(lo);
            if (!b || z*b < w*a) { a = z; b = w; }
        }
        start = end+1n;
        const [m,c] = pts.get(end);
        slope -= m*R;
        base += c;
    }
    return [a*L**BigInt(s),b*L*R**BigInt(s+1)];
}

function ratio(k,n,L,atoms) {
    const K = benchmark(k,n,L), u = online(k,n,L,atoms).value;
    let p = 0n, w = 0n;
    for (const [x,c] of atoms) {
        w += x*(K(p+c)-K(p));
        p += c;
    }
    return [u,w];
}

function separated(k,n,L,[a,b],[u,w]) {
    const d = a*w-b*u;
    if (d <= 0n) return false;
    if (k === 1n) return 2n*L*d > n*a*w;
    return k*(n-k)*(16n*k*L*L*d)**2n > n*(15n*n*n*a*w)**2n;
}

function* trials(k,s,L,H,R) {
    if (k === s) {
        yield {rates: [], atoms: [[H,L]]};
        return;
    }
    const K = benchmark(k,s,L);
    const P = [policy(k,s,L,Array(k*(s-k)).fill(0n))];
    const Q = [1n,L];
    for (;;) {
        const {D,d,y} = game(P.map(p => Q.map(p.cover)),Q.map(K));
        const atoms = law(Q,d,L);
        yield {rates: rounded(P,y,L,R), atoms: roundLaw(atoms,L,H)};
        const reply = online(k,s,L,atoms);
        const add = separate(P,y,D,K,L);
        if (reply.value <= D && add === null) return;
        if (reply.value > D) {
            const row = policy(k,s,L,reply.rates);
            demand(dot(Q.map(row.cover),d) === reply.value, 'response');
            P.push(row);
        }
        if (add !== null) {
            demand(!Q.includes(add), 'column already present');
            Q.push(add);
        }
    }
}

function certificate(k,n) {
    const j = BigInt(k), s = BigInt(n);
    const L = k === 1 ? 512n*s**3n : (32n*s*s+j-1n)/j;
    const H = 4096n*s*s, R = s*H;
    const shorter = trials(k,n-1,L,H,R), longer = trials(k,n,L,H,R);
    let lower = [0n,1n], upper = [1n,1n], rates, atoms;
    for (;;) {
        const left = shorter.next(), right = longer.next();
        demand(!left.done || !right.done, 'full grid did not separate');
        if (!left.done) {
            const trial = left.value.rates, z = guarantee(k,n-1,L,R,trial);
            if (!rates || z[0]*lower[1] > lower[0]*z[1]) {
                rates = trial;
                lower = z;
            }
        }
        if (!right.done && right.value.atoms.length <= 2*k*(n-k)+2) {
            const trial = right.value.atoms, z = ratio(k,n,L,trial);
            if (!atoms || z[0]*upper[1] < upper[0]*z[1]) {
                atoms = trial;
                upper = z;
            }
        }
        if (separated(j,s,L,lower,upper)) {
            // Leave one unit of slack so the independent verifier can
            // replace the grid argument with rational supporting lines.
            const [u,w] = upper;
            for (let q = 1000000n; ; q *= 10n) {
                const b = q*u/w + 1n;
                if (separated(j,s,L,lower,[b+1n,q])) return {k,n,atoms,rates,bound:[b,q]};
            }
        }
    }
}

// Big integers are emitted as decimal strings. The checker reads just this
// data and reconstructs the denominators from the budgets.
function main(args) {
    const [k,n] = args.map(Number);
    demand(args.length === 2 && args.every(s => /^[1-9][0-9]*$/.test(s)) &&
           Number.isSafeInteger(k) && Number.isSafeInteger(n) && k < n,
           'usage: node find.mjs k n (1 <= k < n)');
    demand(Number.isSafeInteger(k*(n-k)), 'decision rectangle too large');
    const result = certificate(k,n);
    console.log(JSON.stringify(result, (_,v) => typeof v === 'bigint' ? String(v) : v));
}
main(process.argv.slice(2));
