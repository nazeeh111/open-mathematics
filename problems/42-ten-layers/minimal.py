"""Small unpruned controls for two-layer minimality and saturation.

Enumerate every pair of matchings, every binary input, and all output
permutations. An isolated first comparison may be repeated or postponed
without changing the image. The literal addition test includes repeats.
"""
from itertools import combinations, permutations, product

from filters import network, representatives
from projections import free, matchings, require


def expand(n, orders):
    """All labeled schedules predicted by the structural characterization."""
    minimal, saturated = set(), set()
    for key in representatives(n)[0]:
        f, s = network(key)
        for p in orders:
            if any(p[a] > p[b] for a, b in f):
                continue
            first = tuple(sorted((p[a], p[b]) for a, b in f))
            second = tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in s))
            minimal.add((first, second))
            if "S0" not in key:
                saturated.add((first, second))
                continue
            pair, = (e for e in first if all(i in free(second, n) for i in e))
            repeat = tuple(sorted(second+(pair,)))
            minimal.add((first, repeat))
            minimal.add((tuple(e for e in first if e != pair), repeat))
    return minimal, saturated


def direct(n):
    orders = list(permutations(range(n)))
    rows = list(matchings(range(n)))

    def run(x, q):
        for r in q:
            for i, j in r:
                if (x >> i & 1) and not (x >> j & 1):
                    x ^= (1 << i) | (1 << j)
        return x

    actual = {q: frozenset(run(x, q) for x in range(1 << n)) for q in product(rows, repeat=2)}
    tables = [[sum((x >> i & 1) << j for i, j in enumerate(p))
               for x in range(1 << n)] for p in orders]
    owner, orbit = {}, []
    for domain in set(actual.values()):
        if domain in owner:
            continue
        copies = {frozenset(t[x] for x in domain) for t in tables}
        for s in copies:
            owner[s] = len(orbit)
        orbit.append(copies)
    tests = [next(iter(g)) for g in orbit]
    contained = {(i, j) for i, g in enumerate(orbit) for j, t in enumerate(tests)
                 if any(s <= t for s in g)}
    dominated = {j for i, j in contained if i != j}
    where = {q: owner[s] for q, s in actual.items()}
    minimal = {q for q, i in where.items() if i not in dominated}

    def saturated(q):
        x = where[q]
        for j in (0, 1):
            r = q[j]
            for edge in r:
                v = list(q)
                v[j] = tuple(e for e in r if e != edge)
                if where[tuple(v)] == x:
                    return False
            for edge in combinations(free(r, n), 2):
                v = list(q)
                v[j] = tuple(sorted(r+(edge,)))
                if (where[tuple(v)], x) in contained:
                    return False
        return True

    sat = {q for q in where if saturated(q)}
    require((minimal, sat) == expand(n, orders), f"two-layer classification at {n}")
    require(len(set(where[q] for q in minimal)) == len(representatives(n)[0]),
            "minimal image count")
    print(n, "wires, schedules, minimal, saturated:", len(actual), len(minimal),
          len(sat), flush=True)


def audit():
    for n in range(2, 7):
        direct(n)
    keys, reps = representatives(18)
    isolated = sum("S0" in k for k in keys), sum("S0" in k for k in reps)
    require(isolated == (81, 75), "isolated pair count")
    print("Isolated pair at width 18, before and after reflection:", *isolated, flush=True)


if __name__ == "__main__":
    audit()
