#!/usr/bin/env python3
"""Additional integer tests of the group comparison. Python 3.10+, no packages."""
from fractions import Fraction
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Assertions are required.")

N = 268
A = N*N
LOSS = A-248**2
# Edge arguments in units of 1/Q, payments in units of 1/S.
Q = 400*A
S = 40*Q**2
R = 400*195472
B = 400*LOSS
CAP = 21*Q//100
cells = [(N, False)] + [(i, False) for i in range(255)] + [(i, True) for i in range(249)]


def g(s):
    return (2*R-s)*s*20


def charge(i, j):
    a, x = cells[i]
    b, y = cells[j]
    if x or y:
        return (B if x else 30*(A-a*a)) + (B if y else 30*(A-b*b))
    return 200*(2*A-a*a-b*b)


def tag(i):
    return 2 if cells[i][1] else int(i > 0)


def pure(a):
    return (A*A-a**4)*(S//(4*A*A))


def ell(a):
    return max(pure(a), (10*N*(N-a)-11*(N-a)**2)*(S//(10*A)))


def sparse(a):
    return (2*N*(N-a)-3*(N-a)**2)*(S//(2*A))


def square(a):
    return R*(N-a)**2*(S//(2*Q*A))


def compare():
    assert Q % 100 == S % (4*A*A) == S % (10*A) == S % (2*Q*A) == 0
    assert 10*g(CAP) > 549*S//100 and 100*g(B) > 38*S
    assert 10*R-5*CAP >= 26*Q and 2*(R-CAP) >= 5*Q
    assert R >= 272*Q//100 and 2*Fraction(272, 500)-Fraction(2, 25) == 1+Fraction(1, 125)
    assert 3-2/Fraction(272, 100)**2 >= Fraction(272, 100)
    assert 2*R >= 5*Q+2*CAP and 2*R-2*CAP-Q >= 4*Q
    size = len(cells)
    ids = range(size)
    floor16 = None
    for i, (x, bad) in enumerate(cells):
        z = A-x*x
        assert ell(x) <= min(S//4, (10*z*A-3*z*z)*(S//(20*A*A)),
                             (168*A+150*z)*S//(1000*A))
        assert sparse(x) <= z*S//(2*A) and 6*sparse(x) <= S
        for j, (y, _) in enumerate(cells):
            if bad:
                # Minimize the two incident costs independently.
                # The other squared column gap can only add to this bound.
                if floor16 is None:
                    side = [min(charge(k, h) for h in ids) for k in ids]
                    floor16 = 2*Q
                floor16 = min(floor16, side[i]+side[j]+400*(x-y)**2)
            w = min(CAP, charge(i, j))
            assert w >= (B if bad else min(CAP, 200*z, B+30*z))
            assert 4*A*A*(ell(x)+ell(y)-pure(x)-pure(y)) >= (
                (x*x-y*y)**2*S - 12*A*(x-y)**2*S//5)
    assert floor16*A == 2*Q*5360
    print("16 minimum loss from local comparison", floor16*A//(2*Q))
    # Four parallel minima, one per objective, for every last cell and
    # maximum tag. Each contribution involves at most the last two entries.
    inf = (100*S,)*4
    best = [[inf]*3 for _ in ids]
    zero = (0,)*4
    for i in ids:
        best[i][tag(i)] = zero
    for step in range(3):
        nxt = [[inf]*3 for _ in ids]
        for i, (a, _) in enumerate(cells):
            rows = [(t, v) for t, v in enumerate(best[i]) if v != inf]
            for j, (b, _) in enumerate(cells):
                w = min(CAP, charge(i, j))
                value = g(w)
                u = value*(5 if step == 1 else 3)//10
                v = value//2
                h = value//2
                k = R*w*(S//(2*Q*Q))+square(a)+square(b)
                if step:
                    u -= ell(a)
                    v -= pure(a)
                    h -= sparse(a)
                    k -= (N-a)*(S//N)
                for t, (u0, v0, h0, k0) in rows:
                    status = max(t, tag(j))
                    u1, v1, h1, k1 = nxt[j][status]
                    nxt[j][status] = (min(u1, u0+u), min(v1, v0+v),
                                      min(h1, h0+h), min(k1, k0+k))
        best = nxt
    for t in range(3):
        costs = [min(row[t][k] for row in best) for k in range(4)]
        assert costs[0] >= 0
        assert costs[1]*100 >= (0, 6, 13)[t]*S
        assert costs[2]*100 >= (0, 6, 19)[t]*S
        if t == 2:
            assert costs[3]*Q*N == S*R*20
        print("row class", t, "minima", *(Fraction(c, S) for c in costs))
    print(size, "cell types", size**4, "rows represented")
    assert 204*Q*N > 1000*R*20


def geometry():
    def gaps(a, b, c, d):
        return (a-b)**2+(c-d)**2, (a-c)**2+(b-d)**2

    for i, j in combinations(range(4), 2):
        for a, b in product(range(N+1), repeat=2):
            q = [N]*4
            q[i], q[j] = a, b
            u, v = gaps(*q)
            fee = sum(map(sparse, q))+(u+v)*(S//A)
            assert fee >= (A-a*b)*(S//A)
    grid = sorted(set([*range(0, N, 17), 248, 250, 254, N]))
    for q in product(grid, repeat=4):
        a, b, c, d = q
        u, v = gaps(*q)
        cost = (A*A-a*b*c*d)*(S//(A*A))
        assert cost <= (3*u+5*v)*(S//(5*A))+sum(map(ell, q))
        assert cost <= (u+v)*(S//A)+sum(map(pure, q))
    print("column placements", 6*(N+1)**2, "grid cases", len(grid)**4)


if __name__ == "__main__":
    compare()
    geometry()
    print("integer comparisons passed")
