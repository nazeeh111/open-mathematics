"""Finite independent checks for staggered-grids.tex.

Run with assertions enabled. The verifier itself does not expand the
sequences, groups or tiles. This program deliberately does for the
specified parameter ranges. It uses the original-input geometry sweep.
"""
from collections import Counter
from math import gcd

from audit_turns import check
from capacity_lift import matches, point, bounds as profile_bounds, verify as profile_verify
from cyclic import Grid
from multiples import bounds, verify
from staggered_grids import Staggered


def arithmetic(stats):
    """Check the two short formulas of Proposition 9.1 by enumeration."""
    for a in range(3, 22):
        for r in range(1, a):
            if gcd(r, a) > 1:
                continue
            for x in range(a):
                p = (a-x+r-1)//r
                if p < 2:
                    continue
                for Q in (p, p+1, 2*p-1, 3*p, 7*p+1):
                    ok = all((x+i*r)//a == i//p for i in range(Q+1))
                    assert matches(Q, x, a, r, p) == ok
                    stats["wall tests"] += 1
            for p in (2, 3, 7, 13):
                for d in (1, 4):
                    for x in range(5*d*p+9):
                        true = max(j*(d*a+r)+(x-j*(d*p+1))//p*a
                                   for j in range(x//(d*p+1)+1))
                        assert point(x, p, a, d, r) == true
                        stats["coordinate maxima"] += 1


def literal(w, stats):
    """Construct the geometry directly, without the prefix-sum formulas."""
    a, b, d, s, t, q, m = w.a, w.b, w.d, w.s, w.t, w.q, w.m
    turns, power = {}, 0
    limit = (m+q-1)//q-w.K
    while power < limit:
        power = min(power+w.K-1, limit)
        turns[q*(power*a//t+1)] = power
    assert len(turns) == w.returns
    k = [m//q+int(j < m%q) for j in range(q)]
    end = max(turns, default=0)
    base = end//q*t
    out = [0]*q
    levels = [0]*(q+1)
    L, z, y, n = [0]*q, 0, 0, 0
    steps = [0]*(q+1)
    for j in range(q):
        steps[j+1] = steps[j]+k[j]*a+1-base
    assert steps[-1] == (s-end)*t
    boxes = []

    def add(x, X, y, Y, vertical=False):
        nonlocal n
        c, r = (a,b) if vertical else (b,a)
        assert 0 <= x <= X <= w.width and 0 <= y <= Y <= w.height
        width, height = X-x, Y-y
        assert width % c == height % r == 0
        if width and height:
            boxes.append(Grid(x, y, c, r, width//c, height//r))
            n += (width//c)*(height//r)

    for i in range(1, s+1):
        if i <= end:
            f = [i*t*j//q for j in range(q+1)]
        else:
            f = [base*j+(i-end)*steps[j]//(s-end) for j in range(q+1)]
        B = [f[j]-levels[j] for j in range(q+1)]
        incoming = out
        if i == s:
            out = [u*b for u in k]
        else:
            out = [d*(f[j+1]-f[j]) for j in range(q)]
        previous = z
        z = turns.get(i-1, previous)
        R = [(t-B[j])*b+(incoming[j]-z*b)*a for j in range(q)]
        if z == previous:
            for j in range(q):
                add(L[j], R[j], y+j*(b-1), y+(j+1)*(b-1))
        else:
            assert len(set(incoming)) == 1
            left = (incoming[0]-z*b)*a
            right = (incoming[0]-previous*b)*a+t*b
            add(0, left, y+q*(b-1), y+q*(b-1)+a*b, True)
            add(right, w.width, y, y+a*b, True)
            pts = sorted(set(L+R+[left,right]))
            assert (pts[0], pts[-1]) == (left,right)
            for x, X in zip(pts, pts[1:]):
                lo = y+sum(v>x for v in L)*(b-1)
                hi = y+a*b+sum(v>x for v in R)*(b-1)
                add(x, X, lo, hi)
            y += a*b
            stats["returns"] += 1
        L = [(t-B[j+1])*b+(out[j]-z*b)*a for j in range(q)]
        row = w.layer(i)
        assert row.y == y and row.offset == z*b and row.total(False) == n
        for j in range(q+1):
            assert sum(L[:j]) == row.sums(j, True)
            assert sum(R[:j]) == row.sums(j, False)
            if j < q:
                assert row.edge(j, True) == L[j] <= R[j] == row.edge(j, False)
            add(R[j] if j<q else 0, L[j-1] if j else w.width,
                y+j*(b-1), y+j*(b-1)+b, True)
        levels = f
        assert row.total(True) == n
        y += b
        stats["layers"] += 1
    for j in range(q):
        add(L[j], w.width, y+j*(b-1), y+(j+1)*(b-1))
    add(0, w.width, y+q*(b-1), w.height)
    assert n == w.count == w.width*w.height//(a*b)
    check(w.width, w.height, a, b, w.count, boxes)
    stats["grid layouts"] += 1
    stats["grid boxes"] += len(boxes)


def profiles(stats):
    for a in range(7, 33):
        for s in range(1, a):
            for t in range(1, a):
                m, q = divmod(s*t, a)
                if not 1 <= q < min(m, a-s, a-t):
                    continue
                M = (m+q-1)//q
                for K in sorted({2, (M+1)//2, M}):
                    if K >= 2 and K*(K-1)+1 >= M:
                        literal(Staggered(a,M,s,t,K),stats)
                if q == 1:
                    continue
                for K in sorted({1, M-1, M, M+1}):
                    for d in (M-1, M, 2**120+37):
                        b = d*a+1
                        W,H = (a+s)*b, (K*a+t)*b
                        upper, plan = bounds(W,H,a,b)
                        N = W*H//(a*b)
                        if K >= M and d >= M:
                            assert plan.count == upper == N
                            stats["positive tests"] += 1
                        elif (K*q < m and K*max(q,2*q-2) < a-t
                              or d < M and s+t <= a):
                            assert plan.count == upper == N-1
                            stats["negative tests"] += 1
    for e in (3, 4, 6, 10):
        M = (e-1)*e+1
        literal(Staggered(4*e*M+2*e+2,M,e*(2*M+1),2*e*M+1,e),stats)


def audit():
    stats = Counter()
    arithmetic(stats)
    print("Arithmetic", dict(stats), flush=True)
    profiles(stats)
    print("Layers", dict(stats), flush=True)
    for W,H,a,b,n in ((336,567,10,21,907), (368,667,11,23,970),
                      (682,1209,15,31,1773), (1147,1702,18,37,2931),
                      (1598,2773,23,47,4099), (1548,1591,14,43,4091),
                      (6734,6643,30,91,16386), (4004,9373,30,91,13747),
                      (3395,1873,56,117,970), (108363,456358,88,881,637864)):
        args = 7*H+5, 7*W+4, 7*b, 7*a
        if a == 56:
            upper, plan = profile_bounds(*args)
            assert profile_verify(*args,n,plan) and not profile_verify(*args,n+1,plan)
        else:
            upper, plan = bounds(*args)
            assert verify(*args,n,plan) and not verify(*args,n+1,plan)
        assert plan.count == upper == n
        check(*args,n,(plan.tile_at(i) for i in range(n)))
        stats["original layouts"] += 1
        stats["tiles"] += n
        print(*args,n,flush=True)
    for key in sorted(stats):
        print(key,stats[key])


if __name__ == "__main__":
    audit()
