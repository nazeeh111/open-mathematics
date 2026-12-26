"""Replay the motions in long-multiples.tex independently of tile access.

Run with Python in the problem directory. This intentionally enumerates
markers on small boards. The production verifier never runs this loop.
"""
from collections import Counter
from math import gcd
from random import Random

from audit_turns import check
from cyclic import verify_grids
from multiples import _Seven, _Three, _Wave, bounds, verify


def spans(w, i):
    """Horizontal extents and phases on the full rows between two markers."""
    vertical = {"E": [], "L": []}
    horizontal = {}
    word, backward, forward = w.state(i)
    x = 0
    for name, columns in word:
        assert columns >= 0
        if name in vertical:
            end = x+columns*w.a
            if columns:
                vertical[name].append((x, end))
        else:
            assert name not in horizontal and columns == w.widths[name]
            end = x+columns*w.b
            shift = -backward if name == 2 else forward[name]
            horizontal[name] = (x, end, shift)
        x = end
    assert x == (w.a+w.s)*w.b
    assert len(horizontal) == len(w.widths)
    return vertical, horizontal


def marker(w, i):
    """Calculate the actual occupancy of a marker row from both neighbors."""
    a, y = w.a, w.mark(i)
    prior, old = spans(w, i-1)
    after, new = spans(w, i)
    intervals = prior["L"]+after["E"]
    for name, width in enumerate(w.widths):
        if not width:
            continue
        x0, x1, before = old[name]
        z0, z1, shift = new[name]
        assert abs(shift-before) <= 1
        if shift == before:
            phase = (y-before) % a
            if phase not in (0, a-1):
                assert x0 == z0
            intervals.append((z0, z1) if phase == 0 else (x0, x1))
        elif shift < before:
            assert (name == 2 or (isinstance(w, _Seven) and name == 0))
            assert (y-shift) % a == 0
            intervals.extend(((x0, x1), (z0, z1)))
        else:
            assert name != 2 and (y-before) % a == 0
    end = missing = 0
    for x, right in sorted(intervals):
        assert end <= x < right, (w, i, intervals)
        missing += x-end
        end = right
    return missing+(w.a+w.s)*w.b-end


def sweep(w, totals):
    assert sum(marker(w, i) for i in range(w.last+1)) == w.b
    totals["marker rows"] += w.last+1
    totals["three" if type(w) is _Three else "extra" if w.extra else "short"] += 1
    v, h = spans(w, -1)
    assert all(s == 0 for x, z, s in h.values())
    v, h = spans(w, w.last)
    assert not v["E"]
    assert all((w.height-s) % w.a == 0 for x, z, s in h.values() if x != z)


def possible_at_boundary(a, d, s, t):
    """Check each split of the weight, with separate tests for the two entrances."""
    m, u = s*t//a, a-t
    w, M = s-m-1, m+1
    if (a, s, t, d) in ((34, 27, 29, 4), (47, 39, 41, 5)):
        return False
    large, small = u//2, (u-1)//2
    if d == u-1:
        beta = 2*M-a+1
        if not any((a-2*large)*i >= large*beta and
                   (a-2*small)*(w-i) >= small*beta for i in range(w+1)):
            return False
    if (u < 5 or d >= m or d not in (u-1, u) or 2*M < a
            or (d == u and (3*M <= 2*a or 2*m < a))):
        return True

    def enough(k, moves, weight, peaks, first):
        size = moves+first
        # In the shifted case each side can receive an entrance
        # contribution from the ranks on the opposite side.
        cost = size*(k+weight+1)-a*weight
        if k == m:
            cost -= w+1-weight - (1-first)
        return cost <= peaks*(a-k-weight)

    for i in range(w+1):
        for f, weight in ((large, i), (small, w-i)):
            p = f//2+1 if d == u-1 else min(f, (f-1)//2+3)
            if not enough(M, f, weight, p, 0):
                break
        else:
            return True
    return d == u and any(enough(m, large, i, (large+1)//2, 0) and
                          enough(m, small, w+1-i, (small+1)//2, 1)
                          for i in range(w+2))


def profile(a, s, t, d, k, l, totals, full):
    b = d*a+1
    Q, R = k*a+s, l*a+t
    args = Q*b, R*b, a, b
    if (k+s) % 2:
        args = 7*R*b+5, 7*Q*b+1, 7*b, 7*a
    upper, plan = bounds(*args)
    m, e = divmod(s*t, a)
    N = Q*R*b//a
    assert N-1 <= plan.count <= upper <= N
    if plan.count < N:
        assert e < min(m, a-s, a-t)
        assert d*e < m or k*l-min(k, l)+1 < m
    if e == 1 and d >= m and k*l-min(k, l)+1 >= m:
        assert plan.count == N
    if e == 1 and min(k, l) >= 2 and plan.count < N:
        dual = m+a-s-t
        if d < dual or k*l+1 < dual:
            assert upper < N
    if k == e == 1 and m >= 2 and t < a-1:
        u = a-t
        first = l >= m and d >= m
        second = l >= u and d >= u-1 and not (l == u == 3 and s == m+2 and d == 2)
        if l == u and m >= u and u >= 4:
            second = second and possible_at_boundary(a, d, s, t)
        assert upper == N-int(not (first or second))
        if upper > plan.count:
            assert u == l and u >= 5 and d >= u-1 and not first
            assert (u, d) not in ((5, 4), (5, 5), (6, 5), (7, 6))
            totals["open at boundary"] += 1
        totals["threshold tests"] += 1
    totals["profiles"] += 1
    if full:
        assert verify(*args, plan.count, plan)
        assert not verify(*args, plan.count+1, plan)
        layouts = [plan.tile_at(i) for i in range(plan.count)]
        check(*args, plan.count, layouts)
        totals["complete layouts"] += 1
        totals["tiles"] += len(layouts)
    elif plan.count > 0 and totals["profiles"] % 79 == 0:
        for i in (0, plan.count//2, plan.count-1):
            assert verify_grids(*args, 1, [plan.tile_at(i)])
            totals["indexed tiles"] += 1


def audit():
    totals = Counter()
    for a in range(3, 42):
        for s in range(1, a):
            if gcd(s, a) != 1:
                continue
            t = pow(s, -1, a)
            m, u = s*t//a, a-t
            for d in sorted({1, max(1, m-1), max(1, m), max(1, u-1), u}):
                for l in sorted({1, max(1, m-1), max(1, m), max(1, u-1), u, u+1}):
                    full = a <= 12 and 2 <= u <= m and d == u-1 and l in (u, u+1)
                    profile(a, s, t, d, 1, l, totals, full)
            if 2 <= u <= m:
                for d in (u-1, u, 13*u):
                    sweep(_Wave(a, d, s, t), totals)
                if u == 3 and s == m+2:
                    for d in (3, 4, 2**240+1):
                        sweep(_Three(a, d, s, t), totals)
    for k in (2, 3, 4, 5, 2**57+1):
        for l in (2, 3, 4, 5, 2**79+1):
            for loss in (0, 1):
                m = k*l-min(k, l)+1+loss
                for d in (m-1, m, m+1):
                    profile(4*m+4, 2*m+1, 2*m+1, d, k, l, totals,
                            k == l == 2 and d == m)
    for a, d, s, t, k, l in ((13, 3, 8, 10, 3, 3), (17, 2, 7, 10, 2, 3),
                             (10, 2, 6, 7, 2, 3), (10, 2, 6, 7, 3, 2)):
        profile(a, s, t, d, k, l, totals, True)
    rng = Random(5520)
    for _ in range(1800):
        a = rng.randrange(2, 150)
        profile(a, rng.randrange(a), rng.randrange(a), rng.randrange(1, 46),
                rng.randrange(1, 40), rng.randrange(1, 40), totals, False)
    for label, value in sorted(totals.items()):
        print(label, value)


if __name__ == "__main__":
    audit()
