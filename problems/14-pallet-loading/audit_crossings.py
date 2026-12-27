"""Expanded audit of successive-crossings.tex, separate from verification.

The first pass compares the crossing inequalities to a scan of the possible
integer weights, including the two orientations of the initial state.
A second pass checks every marker on six families and, at the smallest
long tile side for each, every tile of a scaled, axis-exchanged optimum.
"""
from collections import Counter
from math import gcd

from audit_multiples import marker, possible_at_boundary
from audit_turns import check
from cyclic import verify_grids
from multiples import _Five, _Seven, _pair_excludes, _rank_excludes, bounds, verify


def profiles(stats):
    threshold = {(5, 4): 6, (5, 5): 8, (6, 5): 7, (7, 6): 6}
    for a in range(6, 701):
        for s in range(1, a-1):
            if gcd(a, s) != 1:
                continue
            t = pow(s, -1, a)
            m, u = s*t//a, a-t
            if not 5 <= u <= m:
                continue
            for d in (u-1, u):
                if m <= d:
                    continue
                stats["profiles"] += 1
                pair = _pair_excludes(a, d, s, t, m)
                prior = d == u-1 and _rank_excludes(a, s, t, m)
                if a <= 220 or pair:
                    assert possible_at_boundary(a, d, s, t) == (not (pair or prior))
                    stats["split profiles"] += 1
                if (u, d) in threshold:
                    w = s-m-1
                    g = (a+1)//u-1
                    assert (prior or pair) == (w == u-2 and g >= threshold[u, d])
                    stats["small profiles"] += 1
                if pair or (u, d) in threshold:
                    b = d*a+1
                    args = (a+s)*b, (u*a+t)*b, a, b
                    hi, plan = bounds(*args)
                    assert hi == plan.count == args[0]*args[1]//(a*b)-int(pair or prior)
                    assert verify(*args, hi, plan) and not verify(*args, hi+1, plan)
                if pair:
                    stats["previous exclusions" if prior else "new exclusions"] += 1


def samples(stats):
    for a, s, u in ((34, 27, 5), (39, 31, 5), (20, 17, 7),
                    (27, 23, 7), (34, 29, 7), (41, 35, 7)):
        for d in (max(5, u-1), 7, 12, 2**301+1):
            b = d*a+1
            schedule = (_Five if u == 5 else _Seven)(a, d, s, a-u)
            assert sum(marker(schedule, i) for i in range(schedule.last+1)) == b
            stats["marker rows"] += schedule.last+1
            W, H = (a+s)*b, (u*a+a-u)*b
            args = 11*H+7, 11*W+1, 11*b, 11*a
            n = W*H//(a*b)
            hi, plan = bounds(*args)
            assert plan.transpose and plan.mode == ("five" if u == 5 else "seven")
            assert hi == plan.count == n and verify(*args, n, plan)
            assert not verify(*args, n+1, plan)
            for i in (0, n//2, n-1):
                assert verify_grids(*args, 1, [plan.tile_at(i)])
            if d <= 6:
                check(*args, n, [plan.tile_at(i) for i in range(n)])
                stats["layouts"] += 1
                stats["tiles"] += n
                print(W, H, a, b, n, plan.mode, flush=True)


if __name__ == "__main__":
    totals = Counter()
    samples(totals)
    profiles(totals)
    for key, value in sorted(totals.items()):
        print(key, value)
