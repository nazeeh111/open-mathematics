"""Upper tables for the cutoff comparison and a paid endpoint.

Uniform interpolation and the jump test follow affine-bounds/anc/grid.py.

Integer construction of affine upper certificates on a uniform grid.

The real extension and the passage through an arbitrarily long
decision tree are proved separately. No floating-point arithmetic
is used here, including in the root proposal.
"""

from math import comb, isqrt
from pathlib import Path
from fractions import Fraction
import sys

P, J, S = 10**6, 10**9, 10**12
T = P * J


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def jump(M, R, a, i):
    def works(g):
        X = i * T - R * (P - a) * g
        Y = i * T + R * a * g - R * T
        return g == J or (
            X > 0
            and Y >= 0
            and X**M * (M - 1) ** (M - 1) <= Y ** (M - 1) * M**M * R * T
        )

    lo, hi = -1, J
    while hi - lo > 1:
        g = (lo + hi) // 2
        if works(g):
            hi = g
        else:
            lo = g
    require(works(hi), "jump")
    return hi


def sample(u, p):
    x, r = divmod(max(0, p), T)
    return (T - r) * u[x] + (r * u[x + 1] if r else 0)


def terms(M, R, a, q):
    require(0 < a <= q <= P and a < P and 2 <= M and R > 0, "grid")
    n = (M - 1) * R
    g = [jump(M, R, a, i) for i in range(n + 1)]
    cols = [[(i * S + R - 1) // R for i in range(n + 1)]]
    for b in range(1, M):
        prior = cols[-1]
        row = []
        for i in range(n + 1):
            v, w = (P - a) * g[i], q * g[i]
            l, r = max(0, i * T - R * v), max(0, i * T - R * T + R * w)
            require(0 <= r <= i * T and 0 <= l <= i * T, "shifts")
            # Remove the current value from its own interpolation.
            stay = max(0, T - (i * T - l))
            row.append(0)
            den = (v + w) * T - w * stay
            bill = w * sample(row, l) + v * sample(prior, r)
            step = (bill + den - 1) // den if den else 0
            row[i] = max(prior[max(0, i - R)], step)
            require(
                w * sample(row, l) + v * sample(prior, r) <= (v + w) * T * row[i],
                "line comparison",
            )
        cols.append(row)
    return g, cols


def pack(v):
    require(all(0 <= i < 1 << 64 for i in v), "word size")
    return sum(n << (64 * i) for i, n in enumerate(v))


def limit(k, m):
    h = k*m*(k+m)
    a = 15015*h - 1500*m*m - 10000*k*m - 10300*k*k
    b = 11750*k*m*m
    c = (isqrt((a*S)**2*k*m//(k+m)) + b*S)//(100000*h)
    require(a > 0 and (100000*h*c-b*S)**2*(k+m) <= (a*S)**2*k*m, "allowance")
    return c


def lower_tail(k, m, q):
    n = k+m-1
    return sum(comb(n, i)*q**(n-i)*(P-q)**i for i in range(m))


def fee(k, m, a, q, slope):
    def weight(k):
        return Fraction(lower_tail(k, m, q)-lower_tail(k, m, a), P**(k+m-1))
    # Charges in units of 1/S. The slope is measured in thousandths.
    w = k*weight(k+1) - (k+m)*Fraction(a, P)*weight(k)
    total = Fraction(slope*S,1000)*Fraction(P-a,P)*w
    require(total >= 0, 'charge sign')
    return -(-total//1)


def moves(m, R, a, q):
    n = (m-1)*R
    jumps = [jump(m, R, a, i) for i in range(n+1)]
    steps = []
    for i,g in enumerate(jumps):
        v = (P-a)*g
        low = max(0,i*T-R*v)
        stay = max(0,T-(i*T-low))
        nodes = []
        for w in [a*g,q*g] if a<q else [q*g]:
            high = max(0,i*T+R*w-R*T)
            base = (v+w)*T-w*stay
            require(i*T >= high >= 0 and i*T >= low >= 0 and base > 0, 'debit')
            nodes.append((w,high,base))
        steps.append((max(0,i-R),v,low,nodes))
    return jumps,steps


def table(m, R, a, q, slope):
    n = (m-1)*R
    jumps, steps = moves(m,R,a,q)
    columns = [[(i*S+R-1)//R for i in range(n+1)]]
    cost = slope*(q-a)*1000
    for b in range(1,m):
        prev = columns[-1]
        heights = []
        for i,(j,v,lo,nodes) in enumerate(steps):
            heights.append(0)
            x = sample(heights,lo)
            value = prev[j]
            for t,(w,hi,base) in enumerate(nodes):
                need = w*x + v*(sample(prev,hi)-t*T*cost)
                value = max(value, -(-need//base))
            heights[i] = value
        columns.append(heights)
    return jumps, columns


def certify(l, k, m, R, q):
    h = limit(l,m)
    d = isqrt(l*m*S*S//(l+m))//400
    c = h+d-1
    require(0 < c < k*S and (400*d)**2*(l+m) <= l*m*S*S, "loss")
    den = P**(k+m)
    tail = den-lower_tail(k,m+1,q)
    require(0 < q < P and (k*S-c)*m*tail <= k*c*den, "cutoff")
    g, cols = terms(m,R,q,q)
    root = cols[-1][-1]
    require(root <= h, f"grid {l} {m}")
    return g, cols, root, h, d, c


def input_rows():
    rows = [tuple(map(int,line.split())) for line in
            Path(__file__).with_name("spans.txt").read_text().splitlines()]
    require(len(rows) == len(set(rows)) == 79, "span count")
    current, first = 0, {13:4,14:4,15:5,16:5,17:6}
    for m,a in first.items():
        next_k = a
        while current < len(rows) and rows[current][2] == m:
            l,k,_,R,q = rows[current]
            require(next_k == l and l <= k < 44*m, "span")
            next_k = k+1
            current += 1
        require(next_k == 44*m, "last span")
    require(current == len(rows), "trailing input")
    return rows


def paid():
    k,m,R,a,q,s,c = 5,17,12,340000,410000,300,364000000000
    g,cols = table(m,R,a,q,s)
    z,w = cols[-1][-1],fee(k,m,a,q,s)
    den = P**(k+m)
    tail = den-lower_tail(k,m+1,q)
    require(m*S*tail <= c*den, "paid cap")
    require(z+w <= c <= limit(k,m), "paid root")
    for b in range(1,m):
        for i,t in enumerate(g):
            v = (P-a)*t
            for p in [a,q]:
                u = p*t
                l,r = i*T-R*v,i*T+R*u-R*T
                require(r <= i*T and
                        u*sample(cols[b],l)+v*sample(cols[b-1],r) <=
                        (v+u)*T*cols[b][i]+v*T*s*(p-a)*1000, "paid step")
            require(cols[b-1][max(0,i-R)] <= cols[b][i], "paid baseline")
    return g,cols,z,w


def check():
    total = count = 0
    for l,k,m,R,q in input_rows():
        _,_,root,h,d,c = certify(l,k,m,R,q)
        print(l,k,m,R,q,root,h,d,c)
        count += k-l+1
        total += (m-1)*((m-1)*R+1)
    print("Validated",count,"pairs,",total,"grid steps")
    _,_,z,w = paid()
    print("Paid",z,w,z+w)


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python3 -I -B upper.py")
    check()
