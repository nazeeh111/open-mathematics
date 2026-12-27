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
// Outputs (D,d,y) represent rewards d/D and dual weights y/D.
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
                rows[i][j] = (pivot*rows[i][j] - a*rows[row][j]) / D;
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


function exact(k,s,l,limit=150) {
    let L=BigInt(l)
    const K = benchmark(k,s,L);
    const P = [policy(k,s,L,Array(k*(s-k)).fill(0n))];
    const Q = [1n,L];
    for (let rounds = 1; ; rounds++) {
        if(rounds>limit)return null
        const {D,d,y} = game(P.map(p => Q.map(p.cover)),Q.map(K));
        const atoms = law(Q,d,L);
        const reply = online(k,s,L,atoms);
        const add = separate(P,y,D,K,L);
        if (add === null && reply.value <= D) {
            let total=y.reduce((a,b)=>a+b)
            function gcd(x,y){return y?gcd(y,x%y):x}
            const g=gcd(D,total),f = atoms.reduce((z,[x])=>gcd(z,x),0n)
            const rates= P[0].rates.map((_,i) => {
                const sum = dot(y,P.map(p => p.mass[i]))*L;
                if (!sum) return [0n,1n]
                const good = dot(y,P.map(p => p.mass[i]*p.rates[i])),m=gcd(sum,good)
                return [good/m,sum/m]
            })
            return {k,s,l,a:D/g,b:total/g,atoms:atoms.map(([x,m])=>[x/f,m]),rates,rounds}
        }
        if (reply.value > D) {
            const row = policy(k,s,L,reply.rates);
            demand(dot(Q.map(row.cover),d) === reply.value, 'response');
            P.push(row);
        }
        if (add !== null) { demand(!Q.includes(add),'bad');Q.push(add) }
    }
}

// Let W=1/r-1 for the exact ratio from column generation, and let
// K=L^n. The scalar recurrence should give equality at W. Work from
// the final inequality backwards and maximize over all integer choices.
function scalar(k,n,L,attempt) {
    const sol=exact(k,n,Number(L),attempt);
    demand(sol!==null,"unfinished "+[k,n,L]);
    const K=L**BigInt(n), den=sol.a, w=sol.b-sol.a;
    const A=(L-1n)*K-L*(L-1n)**BigInt(n);
    let power=1n,u=A*den-K*w;
    for(let t=1;t<n;t++) {
        const old=u;
        power*=L;
        u=-K*den*power;
        for (let i=1n;i<L;i++){
            let f=i*old-power*(den*i**BigInt(n)+K*w);
            if(f>u)u=f;
        }
    }
    demand(u===0n,'scalar failure at '+[n,L]);
    return sol;
}
let comparisons=0;
for(let n=2;n<=7;n++){
   let prev=null, count=0;
   for(let L=2n;L<=24n;L++) {
       let x=scalar(1,n,L,640);
       if(prev) demand(x.a*prev.b<x.b*prev.a, "strictness");
       prev=x;
       comparisons++;count++;
   }
   console.log(n,count,"last",String(prev.a),String(prev.b));
}
console.log(comparisons,"exact infima matched");
