"""Independent finite replays for horizontal-ranks.tex.

The q loop, the scan of the two integer weights and the expansion into
tiles are intentional here. None is part of the certificate verifier.
"""
from collections import Counter
from math import gcd

from audit_multiples import marker, possible_at_boundary
from audit_turns import check
from multiples import _Carry, _Wave, _first_run, _rank_excludes, bounds, verify


def search(a, d, s, t, stats):
    """Spend supplies one move at a time for every proposed first length."""
    u = a-t
    M = s*t//a+1
    n, b = d*M+1, d*a+1
    w = s-M
    sizes = w//2, (w+1)//2
    first = n+d-u+1
    valid = []
    for q in range(t+1 if sizes[0] else 1):
        stats["first lengths"] += 1
        unused = first-q*d*sizes[0]
        if unused < 0 or unused+n > b:
            continue
        left = [0, 0]
        done = [q, 0]
        for j in range(1, u):
            supply = n+unused if j == 1 else n
            if supply > b-sum(left):
                break
            side = j % 2
            left[side] += supply
            if j == u-1:
                if sum(left) == b and all(done[i] == t or not sizes[i] for i in (0, 1)):
                    valid.append(q)
                break
            if sizes[side]:
                cost = sizes[side]*d
                while left[side] >= cost and done[side] < t:
                    left[side] -= cost
                    done[side] += 1
    return min(valid, default=None)


def profile(a, d, s, t, stats):
    u, m = a-t, s*t//a
    w = s-m-1
    args = (a+s)*(d*a+1), (u*a+t)*(d*a+1), a, d*a+1
    n = args[0]*args[1]//(args[2]*args[3])
    upper, p = bounds(*args)
    assert n-1 <= p.count <= upper <= n
    assert verify(*args, p.count, p)
    assert not verify(*args, p.count+1, p)
    q = _first_run(a, d, s, t)
    assert q == search(a, d, s, t, stats), (a, d, s, t)
    if q is not None:
        assert p.count == n
        if a <= 30:
            v = _Carry(a, d, s, t, q)
            assert not v.extra and v.last == (u-1)*(a-1)
            vacancies = [marker(v, i) for i in range(v.last+1)]
            assert sum(vacancies) == v.b
            stats["marker rows"] += len(vacancies)
    if d == u-1:
        beta = 2*m+3-a
        need = u//2, (u-1)//2
        possible = any([all((a-2*j)*z >= j*beta for j, z in zip(need, (i, w-i)))
                        for i in range(w+1)])
        rank = not possible or (a, s, t) == (34, 27, 29)
        assert rank == _rank_excludes(a, s, t, m)
        assert upper <= n-int(rank)
        stats["integer splits tested"] += w+1
        if rank:
            stats["excluded"] += 1
    if d in (u-1, u):
        assert upper == n-int(not possible_at_boundary(a, d, s, t))
    if u == 4 or u == 5 and d == 4:
        assert p.count == upper == n-int(u == 5 and w == 3 and a >= 34)
    if _Wave(a, d, s, t).extra and p.mode == "carry":
        stats["new layouts"] += 1
    if p.count < upper:
        stats["inconclusive"] += 1
    stats["profiles"] += 1


def audit():
    stats = Counter()
    for a in range(6, 73):
        for s in range(1, a-1):
            if gcd(a, s) != 1:
                continue
            t = pow(s, -1, a)
            u, m = a-t, s*t//a
            if 4 <= u <= m:
                for d in (u-1, u, u+1, 2**211+1):
                    profile(a, d, s, t, stats)
    for W, H, a, b, opt in (
            (646, 1734, 11, 34, 2995),
            (1196, 3266, 15, 46, 5661),
            (1425, 4503, 14, 57, 8041),
            (1825, 7519, 18, 73, 10443),
            (6084, 19773, 29, 117, 35455),
            (8357, 27263, 34, 137, 48912),
            (10990, 35953, 39, 157, 64530)):
        args = (7*H+5, 7*W+3, 7*b, 7*a)
        upper, plan = bounds(*args)
        assert upper == plan.count == opt
        assert verify(*args, opt, plan) and not verify(*args, opt+1, plan)
        check(*args, opt, [plan.tile_at(i) for i in range(opt)])
        stats["layouts replayed"] += 1
        stats["tiles"] += opt
        print(W, H, a, b, opt, plan.mode, flush=True)
    for label, count in sorted(stats.items()):
        print(label, count)


if __name__ == "__main__":
    audit()
