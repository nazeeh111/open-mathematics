"""Finite checks for displacement.py. Run python3 -B audit_displacement_bounds.py.

The loops here are confined to the displayed small parameters. This file
is not imported by the classifier. The full geometric audit of the fixed
upper bound is separate. Here we replay its lower bound and flag the use
of its independent upper bound.
"""
from collections import Counter
from math import gcd
from random import Random
from unittest.mock import patch

import displacement as disp

from audit_turns import check
from classify import classify
from cyclic import verify_grids
from displacement import bounds, path_test, transfer, verify


def literal(a, b, s, t, R, visits):
    """Enumerate the displayed constraints directly on small inputs."""
    W, H = (a+s)*b, t*b+a*R
    h = pow(b, -1, a)
    d, e = (h*b-1)//a, s*t*b % a
    m = (s*t-h*e)//a
    assert 0 < e and s+h*e < a and s*t == a*m+h*e
    for U, V in ((W % a, H % a), (W % a-a, H % a-a)):
        F, B = (e*b-U*V)//a, (s*V-e)//a
        assert a*F == e*b-U*V and a*B == s*V-e
        for delta in range(e+1):
            mu = e-delta
            residues = {(B+h*r-d*delta) % a for r in range(F+1)}
            for L in range(-mu-delta//h, mu+1):
                if L % a not in residues:
                    continue
                for c in range(-1, R//b+3):
                    D = t+h*L+a*c
                    if not t+m <= D <= (H+b-1)//b or b*c+d*L > R:
                        continue
                    if visits:
                        if mu == 0 and (L or m > h*delta*c):
                            continue
                        if 2*h*e < a and m > h*(delta*c+L):
                            # Count admissible positive f directly by height.
                            K = sum((f*a+t-2*h*mu)*b <= H for f in range(1, R//b+3))
                            if not K or a-t > K*h*mu+delta:
                                continue
                            if not delta:
                                f = sum(i*a+t-2*h*mu <= D for i in range(1, R//b+3))
                                if a-t > h*e*f:
                                    continue
                    return True
    return False


def compare_sections():
    """Stress the lattice subproblem beyond the small board sweep."""
    rng = Random(5526)
    counts = Counter()
    solve = disp.feasible

    def observe(planes):
        result = solve(planes)
        counts[len(planes), result is not None] += 1
        return result

    with patch.object(disp, "feasible", side_effect=observe):
        for _ in range(2000):
            a = rng.randint(20, 120)
            h = rng.choice([i for i in range(1, 7) if gcd(a, i) == 1])
            d = rng.randint(1, 2*a)
            B, F = rng.randrange(-a, a), rng.randrange(0, 8)
            e, c = rng.randint(4, 15), rng.randint(0, 7)
            lo, hi = sorted(rng.choices(range(-e, e+1), k=2))
            left, right = 0, rng.randint(3, e)
            demand = rng.choice((None, rng.randrange(2*e)))
            args = a, h, d, B, F, e, c, lo, hi, left, right, demand
            truth = any(-e+delta-delta//h <= L <= e-delta
                        and (demand is None or L+c*delta >= demand)
                        and (L+d*delta-B-h*r) % a == 0
                        for delta in range(left, right+1)
                        for L in range(lo, hi+1) for r in range(F+1))
            assert disp._section(*args) == truth, (args, truth)
    assert all(counts[sz, passed] for sz in (8, 9) for passed in (True, False))
    print("2000 integer sections, lattice calls by plane count and result", dict(counts))


def compare_paths():
    counts = Counter()
    for a in range(3, 17):
        for b in (*range(a+1, 2*a+1), a*a+1):
            if gcd(a, b) != 1:
                continue
            h = pow(b, -1, a)
            for s in range(1, a):
                for t in range(1, a):
                    e = s*t*b % a
                    if not e or s+h*e >= a:
                        continue
                    for R in (0, b//2, b-1, b, 2*b-1, 3*b+1):
                        args = (a+s)*b, t*b+a*R, a, b
                        truth = tuple(literal(a, b, s, t, R, v) for v in (False, True))
                        got = tuple(path_test(*args, visits=v) for v in (False, True))
                        assert got == truth, (args, got, truth)
                        assert not got[1] or got[0]
                        counts[got] += 1
    assert all(counts[k] for k in ((True, True), (True, False), (False, False)))
    print("Path boards", sum(counts.values()), "by plain and strengthened results", dict(counts))


def compare_cuts():
    """Truncate the two top grids at a common horizontal boundary."""
    count = tiles = 0
    for a in range(3, 10):
        for b in range(a+1, a+7):
            if gcd(a, b) != 1:
                continue
            h = pow(b, -1, a)
            for s in range(1, a):
                for t in range(1, a):
                    e = s*t*b % a
                    eta = a - t*b % a
                    C = (s*eta+e)//a
                    if not e or eta % C or eta*(a-s*b % a) > e*b:
                        continue
                    W = (a+s)*b
                    H = (eta//C+1)*(a-h*C % a)*b + C
                    n = W*H//(a*b)
                    args = W, H, a, b
                    z = bounds(*args)
                    assert z.lower == n and z.plan.cut == H
                    physical(args, n, z.plan)
                    count += 1
                    tiles += n
    print("Full backward prefixes", count, "tiles", tiles)


def compare_periods():
    stats = Counter()
    for a in range(3, 20):
        for h in range(1, a):
            if gcd(h, a) != 1:
                continue
            for x in range(1, (a-1)//h+1):
                s = h*x
                for t in range(1, a-s+1):
                    M, e = divmod(x*t, a)
                    K = max(1, (M+e-1)//e) if e else 1
                    for b in (a+pow(h, -1, a), (x+1)*a+pow(h, -1, a)):
                        impossible = not e or x*(t*b % a) > e*b
                        sharp = a-t > K*h*e and M >= K*(e-1)
                        for R in sorted({b, max(b, K*b-1), K*b, K*b+1}):
                            args = (a+s)*b, t*b + a*R, a, b
                            N = args[0]*args[1]//(a*b)
                            z = bounds(*args)
                            assert z and N-1 <= z.lower <= z.upper <= N, (args, z)
                            if impossible or R >= K*b or sharp:
                                target = N - int(impossible or R < K*b)
                                assert z.lower == z.upper == target, (args, z, target)
                                stats["theorem"] += 1
                            else:
                                stats["outside converse"] += 1
                            assert verify(*args, z.lower, z.plan)
                            assert not verify(*args, z.lower+1, z.plan)
    print("Period boards", sum(stats.values()), dict(stats))


def compare_tail():
    total = 0
    # Both parities of floor(T/a), plus one small inverse family without
    # a state count. No early optimum values are assigned in this audit.
    for W, a, b in ((2349, 20, 81), (2929, 20, 101), (1200, 19, 48)):
        tr = transfer(W, a, b)
        assert tr and tr.tail_count(tr.start-1) is None, (W, a, b)
        for X in range(tr.start, tr.T+2*a+1):
            z = bounds(W, X, a, b)
            assert z.exact and tr.tail_count(X) == z.lower, (W, a, b, X, tr, z)
            total += 1
        assert tr.tail_count(tr.T) == tr.tail_count(tr.last_failure)+tr.Q+1
        print("Tail", W, a, b, "from", tr.start, "last failure", tr.last_failure,
              "deterministic and unrestricted states", tr.deterministic_states, tr.states)
    print("Exact tail lengths checked", total)


def physical(args, n, plan):
    """Read every tile. Check both geometric separation and unit-row occupancy."""
    A, B, u, v = args
    scale = gcd(u, v)
    W, H = A//scale, B//scale
    occupied = [0]*H
    tiles = []
    for i in range(n):
        g = plan.tile_at(i)
        assert g.columns == g.rows == 1
        assert min(g.x, g.y) >= 0 and g.x+g.w <= W and g.y+g.h <= H
        mask = ((1 << g.w)-1) << g.x
        for y in range(g.y, g.y+g.h):
            assert not occupied[y] & mask, (args, i, g)
            occupied[y] |= mask
        tiles.append(g)
    assert sum(row.bit_count() for row in occupied) == n*(u//scale)*(v//scale)
    check(*args, n, tiles)


def replay():
    total, layouts, decisions = 0, 0, Counter()
    cases = (
        (992, 1613, 21, 32, 2380), (992, 1634, 21, 32, 2412),
        (992, 1655, 21, 32, 2443), (1584, 4176, 19, 48, 7252),
        (899, 1479, 19, 29, 2412), (4233, 6690, 33, 83, 10338),
        (4233, 6723, 33, 83, 10390), (2349, 7189, 20, 81, 10423),
        (2349, 7209, 20, 81, 10453), (567, 1405, 16, 27, 1844),
        (130, 241, 9, 10, 348), (2079, 5797, 25, 63, 7652),
        (143, 235, 10, 13, 258), (290, 523, 7, 29, 747),
        (525, 593, 19, 21, 780), (5198, 6577, 28, 113, 10804),
        (432, 216, 13, 24, 298), (432, 528, 13, 24, 730),
        (130, 37, 7, 10, 68),
    )
    for W, H, a, b, n in cases:
        for args in ((W, H, a, b), (7*H+5, 7*W+3, 7*b, 7*a)):
            z = bounds(*args)
            assert z.lower == z.upper == n and verify(*args, n, z.plan)
            assert not verify(*args, n+1, z.plan)
            physical(args, n, z.plan)
            total += n
            layouts += 1
        # This also works with a dispatcher that already calls bounds().
        # Any prior UNKNOWN remains a non-answer in this comparison.
        args = W, H, a, b
        for target, expected in ((n, "YES"), (n+1, "NO")):
            verdict = classify(*args, target).result
            assert verdict in (expected, "UNKNOWN"), (args, target, verdict)
            decisions[expected, verdict] += 1
        print("Exact", *args, n, z.proof)
    print("Full layouts", layouts, "tiles", total, "classifier comparisons", dict(decisions))


def large():
    probes = 0
    for bits in (13, 47, 85):
        z = 1 << bits
        x = z*(3*z+1)
        a, t = 9*z**3+3*z*z+3, 3*z**3+1
        b = (x+1)*a + pow(z, -1, a)
        P = (a+z*x)*b, (z*a+t)*b, a, b
        x = z*z+1
        a = z*z*x+1
        b = z*(a-x)
        R = z*b - (z*z-1)*z
        C = (a+z*x)*b, (a-z**3)*b+a*R, a, b
        for W, H, a, b in (P, C):
            for j in (-1, 0, 1):
                args = W, H+j*a, a, b
                n = W*args[1]//(a*b) - int(j < 0)
                result = bounds(*args)
                assert result.upper == result.lower == n
                plan = result.plan
                assert verify(*args, n, plan)
                for i in (0, n//2, n-1):
                    assert verify_grids(*args, 1, [plan.tile_at(i)])
                    probes += 1
            print("Parameter bits", bits, "count bits", n.bit_length(), plan.method)
    print("Large indexed probes", probes)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O to enable the audit assertions")
    compare_sections()
    compare_paths()
    compare_cuts()
    compare_periods()
    compare_tail()
    replay()
    large()
