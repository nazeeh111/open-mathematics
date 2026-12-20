"""Create the possible integral factors and the matching at two."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product, combinations_with_replacement
from math import prod
from mirrors import initial, valuation, split, alternating


def splitword(g, links, eq, free, left, right):
    w = g[left : right + 1]
    neweq = []
    for row in eq:
        if any(row[left:right]):
            assert not any(row[:left] + row[right:])
            neweq.append(row[left:right])
    newlinks = []
    for a, b, t in links:
        if left <= a <= right:
            assert b <= right
            newlinks.append((a - left, b - left, t))
    return (
        w,
        tuple(newlinks),
        tuple(neweq),
        tuple(q - left for q in free if left <= q < right),
    )


def layouts(g, links, eq, free):
    # Insert exactly the ordinary H that belong to a maximal matched interval.
    v = sum(valuation(t.denominator, 2) for t in g)
    marks = sum(t.numerator * t.denominator % 2 for t in g)
    wt = prod(1 + x * x for x in g)
    for r in range(max(2, 2 * v - marks), 2 * v + 1):
        target = wt * (1 << r)
        assert (
            target.denominator == 1
            and valuation(target.numerator, 2) == marks + r - 2 * v
        )
        if (
            marks + r == 2 * v
            and target > 5
            and sum(t.denominator % 2 == 0 for t in g) < 2
        ):
            continue
        for counts in combinations_with_replacement(
            (-1,) + free + (len(g) - 1,), r - 2
        ):
            cnt = Counter(counts)
            cnt[-1] += 1
            cnt[len(g) - 1] += 1
            w = [F(1)] * cnt[-1]
            pos = []
            for i, t in enumerate(g):
                pos.append(len(w))
                w.append(t)
                w.extend([F(1)] * cnt[i])
            possible = set()
            for i in range(len(g) - 1):
                if i not in free:
                    possible.add(pos[i])
            needed = set(range(len(w) - 1)) - possible
            rows = []
            for e in eq:
                row = [0] * (len(w) - 1)
                for i, k in enumerate(e):
                    if k:
                        assert i not in free
                        row[pos[i]] = k
                rows.append(tuple(row))
            yield (
                tuple(w),
                tuple((pos[a], pos[b], t) for a, b, t in links),
                tuple(rows),
                needed,
                int(target),
            )


def arcs(w, needed, wt):
    """Every newly inserted sign belongs to a matched interval. No unmatched
    mark can occur in the interior of another pair. Allow it at top level."""
    marks, poles, _ = split(w, 2)
    n = len(w) - 1
    mass = [valuation(x.denominator, 2) for x in w]
    nmarks = len(marks)

    @cache
    def inside(lo, hi):
        if lo == hi:
            return [((), ())]
        out = []
        a = marks[lo]
        for j in range(lo + 1, hi, 2):
            b = marks[j]
            t = (j - lo + 1) // 2
            if sum(mass[a : b + 1]) < t:
                continue
            eq = (alternating(n, a, b, poles),) if t == 1 else ()
            for (rows, nested), (more, later) in product(
                inside(lo + 1, j), inside(j + 1, hi)
            ):
                out.append((rows + more + eq, ((a, b, t),) + nested + later))
        return out

    @cache
    def outer(start):
        if start == nmarks:
            return [((), ())]
        a = marks[start]
        out = []
        if a > 0 and a - 1 not in needed and a not in needed:
            out.extend(outer(start + 1))
        for j in range(start + 1, nmarks, 2):
            b = marks[j]
            t = (j - start + 1) // 2
            if b < n and b in needed:
                continue
            # The single outer pair would force the one-site theorem.
            if a == 0 and b == n and wt > 5:
                continue
            if sum(mass[a : b + 1]) != t:
                continue
            eq = (alternating(n, a, b, poles),) if t == 1 else ()
            for (rows, nested), (more, later) in product(
                inside(start + 1, j), outer(j + 1)
            ):
                out.append((rows + more + eq, ((a, b, t),) + nested + later))
        return out

    for rows, intervals in outer(0):
        if len(intervals) != sum(mass):
            continue
        assert all(any(a <= k < b for a, b, t in intervals) for k in needed)
        yield rows, intervals


def cases(specs):
    """Try every consecutive set of the integral pieces at the odd primes."""
    seen = set()
    for i, d, g, links, eq, free in specs:
        for l in (0,) + tuple(x + 1 for x in free):
            for r in free + (len(g) - 1,):
                if r < l:
                    continue
                sig = splitword(g, links, eq, free, l, r)
                if sig in seen:
                    continue
                seen.add(sig)
                for arr in layouts(*sig):
                    w, pairs, rows, needed, wt = arr
                    for more, blocks in arcs(w, needed, wt):
                        rays = initial(len(w) - 1, rows + more)
                        if not rays:
                            continue
                        tests = tuple(
                            sorted(
                                [(a, b, 2**k) for a, b, k in blocks if k >= 2],
                                key=lambda t: t[1] - t[0],
                            )
                        )
                        yield i, d, l, r, w, pairs, rays, tests, wt, blocks
