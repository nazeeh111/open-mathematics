"""Enumerate signed incidence patterns around a completely specified centre.

Wire numbers and times start at zero internally. Positive pulses are ones
in the left block. Negative pulses are zeroes in the right block.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial
import subprocess


def require(value, message):
    if not value:
        raise ValueError(message)


def bits(x):
    while x:
        j = x & -x
        yield j.bit_length()-1
        x -= j


def decode(code, m):
    require(len(code) % m == 0, "truncated centre")
    rows = []
    for t in range(0, len(code), m):
        a = tuple(map(int, code[t:t+m]))
        require(all(0 <= j < m and a[j] == i for i, j in enumerate(a)), "bad layer")
        rows.append(tuple((i, j) for i, j in enumerate(a) if i < j))
    return tuple(rows)


def encode(rows, m):
    code = []
    for row in rows:
        a = list(range(m))
        for i, j in row:
            require(0 <= i < j < m and a[i] == i and a[j] == j, "bad matching")
            a[i], a[j] = j, i
        code.extend(map(str, a))
    return "".join(code)


def relabel(rows, order):
    a = list(order)
    out = []
    for row in rows:
        edges = []
        for i, j in row:
            if a[i] > a[j]:
                a[i], a[j] = a[j], a[i]
            edges.append((a[i], a[j]))
        out.append(tuple(sorted(edges)))
    require(a == list(range(len(a))), "nonidentity terminal permutation")
    return tuple(out)


def centres(binary, m, d):
    """Every omitted code is explicitly reached by a relabeling of one retained."""
    totals = []
    reps = []
    for k in range(m//2+1):
        lines = subprocess.check_output([str(binary), "list", str(m), str(d), str(k)],
                                        text=True).splitlines()
        todo = set(lines)
        require(len(lines) == len(todo), "duplicate sorter")
        count = comb(m, 2*k)*factorial(2*k)//(2**k*factorial(k))
        totals.append((len(todo), count))
        start = tuple((i, i+1) for i in range(0, 2*k, 2))
        for code in sorted(lines):
            if code not in todo:
                continue
            rows = decode(code, m)
            require(rows[0] == start and len(rows) == d, "wrong opening")
            orbit = set()
            for pairs, raw in product(permutations(range(k)), permutations(range(2*k, m))):
                order = [u for i in pairs for u in (2*i, 2*i+1)] + list(raw)
                orbit.add(encode(relabel(rows, order), m))
            require(code in orbit and orbit <= todo, "unaccounted relabeling")
            todo -= orbit
            reps.append(code)
        require(not todo, "missed a centre")
    return sorted(reps), totals


@lru_cache(None)
def inputs(m):
    return tuple(sum(1 << x for x in range(1 << m) if x >> i & 1) for i in range(m))


def step(signals, row):
    y = list(signals)
    for i, j in row:
        y[i], y[j] = y[i] & y[j], y[i] | y[j]
    return y


def bad(signals):
    mask = 0
    for x, y in zip(signals, signals[1:]):
        mask |= x & ~y
    return mask


def schedules(rows, m):
    """Map each sequence of effective contacts to its possible two-neighbour sets.

    For each idle slot, explicitly flip its one to zero on every word and
    test the remaining rows. No other internal gate may be added here.
    """
    output = []
    nonempty = (1 << (1 << m))-2
    for sign in (0, 1):
        def physical(i):
            return m-1-i if sign == 0 else i

        P = [tuple((physical(j), physical(i)) if sign == 0 else (i, j)
                   for i, j in row) for row in rows]
        slots = []
        v = inputs(m)
        for t, row in enumerate(P):
            v = step(v, row)
            free = set(range(m)) - {i for g in row for i in g}
            available = []
            for i in sorted(free):
                w = v.copy()
                w[i] = 0
                for later in P[t+1:]:
                    w = step(w, later)
                available.append((physical(i), v[i], bad(w) & v[i]))
            slots.append(available)
        require(not bad(v), "centre does not sort")
        results = defaultdict(set)

        def route(t, W, path, pair):
            if not W:
                results[path].add(pair)
                return
            if t == len(P):
                return
            route(t+1, W, path, pair)
            for u, hit, fail in slots[t]:
                if W & hit and not W & fail:
                    route(t+1, W & ~hit, path+((t, u),), pair)

        for i, j in combinations(range(m), 2):
            X = inputs(m)
            W = nonempty & ~X[physical(i)] & ~X[physical(j)]
            route(0, W, (), (1 << i) | (1 << j))
        for path, pairs in results.items():
            output.append((sign, path, tuple(sorted(pairs))))
    return sorted(output, key=lambda h: (len(h[2]), h[0], h[1]))


def maximum(routes, m):
    masks = [0]*m
    for _, _, pairs in routes:
        for e in pairs:
            i, j = bits(e)
            masks[i] |= 1 << j
            masks[j] |= 1 << i
    possible = {0}
    for mask in masks:
        possible |= {a | (1 << j) for a in possible for j in bits(mask & ~a)}
    return max(a.bit_count() for a in possible)


def compatible(left, right, d):
    sign, path, _ = left
    other, trail, _ = right
    if sign != other:
        return set(path).isdisjoint(trail)
    # Must allow a common idle layer for the merger. All common contacts
    # come after that layer. All contacts demanding different partners
    # at the same time come before it.
    a, b = dict(path), dict(trail)
    common = a.keys() & b.keys()
    before = max((t for t in common if a[t] != b[t]), default=-1)
    after = min((t for t in common if a[t] == b[t]), default=d)
    return any(t not in a and t not in b for t in range(before+1, after))


def groups(routes, m, d, k):
    """Multisets of k routes satisfying the two path bounds."""
    n = len(routes)
    follow = [{j for j in range(i, n) if compatible(x, routes[j], d)}
              for i, x in enumerate(routes)]
    loads = Counter()
    costs = []
    for sign, path, _ in routes:
        costs.append([((t, i), 1 << p, 1 << t) for p, (t, i) in enumerate(path)] +
                     [((d, sign), 1 << len(path), 1 << d)])

    def rec(active, chosen):
        if len(chosen) == k:
            yield chosen
            return
        for i in sorted(active):
            if any(loads[q]+v > cap for q, v, cap in costs[i]):
                continue
            for q, v, _ in costs[i]:
                loads[q] += v
            yield from rec(active & follow[i], chosen+(i,))
            for q, v, _ in costs[i]:
                loads[q] -= v

    yield from rec(set(range(n)), ())


def signs(routes, group):
    """Assign two neighbours to each exterior wire with incidence at most two."""
    left, right = [], []

    def rec(k, once, twice):
        if k == len(group):
            yield tuple(sorted(left)), tuple(sorted(right))
            return
        i = group[k]
        sign, _, masks = routes[i]
        side = right if sign else left
        for e in masks:
            if twice & e or (k and i == group[k-1] and side[-1] > e):
                continue
            side.append(e)
            yield from rec(k+1, once | e, twice | (once & e))
            side.pop()

    yield from rec(0, 0, 0)


def coverage(binary, m, d):
    codes, counts = centres(binary, m, d)
    print("Centre", m, d, "counts by opening", counts, "total",
          sum(a*b for a, b in counts), "representatives", len(codes), flush=True)
    reachable = Counter()
    results = []
    num_groups = successful = survivors = 0
    for code in codes:
        R = schedules(decode(code, m), m)
        h = maximum(R, m)
        reachable[h] += 1
        if h < m-1:
            continue
        assignments = set()
        for group in groups(R, m, d, m-1):
            num_groups += 1
            patterns = set(signs(R, group))
            if patterns:
                successful += 1
                assignments.update(patterns)
        if assignments:
            survivors += 1
            results.extend((code, low, high) for low, high in sorted(assignments))
    print("Matching histogram", sorted(reachable.items()), "route multisets", num_groups,
          "labelled", successful, "centres left", survivors, "patterns", len(results),
          flush=True)
    return results
