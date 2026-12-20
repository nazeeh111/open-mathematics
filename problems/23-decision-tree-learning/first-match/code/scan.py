"""First-match counts and face filling, independently of the rank proof.

Python 3.10+ and the standard library suffice. Run with assertions enabled.
Truth sets on n variables are integers with 2**n bits. No family of
ordered decision lists is materialized. A suffix depends on the set of
points still waiting for a first hit, even if many preceding orders lead
to that set.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
import json


def indices(n, d):
    for k in range(d, -1, -1):
        for group in combinations(range(n), k):
            yield sum(1 << i for i in group)


def scan(n, d):
    """Independent implementation using literal conjunctions."""
    pending = set(range(1 << n))
    counts = []
    for pos in indices(n, d):
        hit = {x for x in pending if pos & x == pos}
        assert hit
        counts.append(len(hit))
        pending.difference_update(hit)
    assert not pending
    return tuple(sorted(counts, reverse=True))


def formula(n, d):
    a = [1]*sum(comb(n, j) for j in range(d))
    for l in range(d, n+1):
        a.extend([1 << (n-l)]*comb(l-1, d-1))
    return tuple(sorted(a, reverse=True))


def caps(hist, m):
    return sum(min(k, m)*count for k, count in hist.items())


def faces(n, d):
    """All exact codimension-d faces, including signs."""
    for indices_ in combinations(range(n), d):
        mask = sum(1 << i for i in indices_)
        raw = [0]*(1 << n)
        for x in range(1 << n):
            raw[x & mask] |= 1 << x
        yield from filter(bool, raw)


def exhaust(n, d, histogram):
    """Exact optimum over ALL signs and orders, then a closure computation."""
    full = (1 << (1 << n))-1
    layers = [tuple(faces(n, i)) for i in range(d+1)]
    patterns = tuple(t for row in layers for t in row)
    width = 1 << (n-d)

    @lru_cache(None)
    def solve(pending):
        if not pending:
            return (0,)*(width+1)
        best = [0]*(width+1)
        for t in patterns:
            entered = pending & t
            if entered:
                suffix = solve(pending ^ entered)
                r = entered.bit_count()
                for m in range(1, width+1):
                    best[m] = max(best[m], suffix[m]+min(r, m))
        return tuple(best)

    optimal = solve(full)
    states = solve.cache_info().currsize
    assert optimal == tuple(caps(histogram, i) for i in range(width+1))
    solve.cache_clear()

    # Minimum allowance to fill starting with a fixed VACANT set.
    # Use a minimax optimum over the next exact-dimensional face.
    need = [0]*(full+1)
    mi = [1 << n]*(width+1)
    for vacant in range(1, full+1):
        least = width
        for f in layers[-1]:
            batch = f & vacant
            if batch:
                least = min(least, max(need[vacant ^ batch], batch.bit_count()))
                if least == 1:
                    break
        need[vacant] = least
        mi[least] = min(mi[least], (1 << n)-vacant.bit_count())
    for k in range(1, width+1):
        mi[k] = min(mi[k], mi[k-1])
    assert tuple((1 << n)-v for v in mi) == optimal
    return dict(n=n, d=d, states=states, seed_sizes=mi,
                capped_hit_counts=optimal, initial_subsets=full+1)


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    covered, cases, non_powers = [], 0, 0
    for n in range(1, 11):
        for d in range(1, n+1):
            first = scan(n, d)
            assert first == formula(n, d) and sum(first) == 1 << n
            hist = Counter(first)
            if n <= 4:
                covered.append(exhaust(n, d, hist))
            curr = 0
            for h in range(1 << n):
                if h == 0:
                    add = sum(comb(n, j) for j in range(d+1))
                else:
                    add = comb(n-h.bit_length(), d)
                    non_powers += int(h.bit_count() > 1)
                curr += add
                assert curr == caps(hist, h+1)
                cases += 1
    # A test that can distinguish the direction of the majorization.
    # Cutting on x0 then taking a default on three bits beats the scanner.
    assert caps(Counter((4, 4)), 1) < caps(Counter(scan(3, 1)), 1)
    assert sum((4, 4)[:2]) > sum(scan(3, 1)[:2])
    return dict(max_scan_dimension=10, caps_checked=cases,
                steps_from_nonpowers=non_powers, complete_search=covered)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
