"""Separating the four largest with the maximum available at time four."""
from collections import Counter
from itertools import combinations
from projections import matchings, require
from selection import Selection
from suffix import window, outputs
from transfer import network

# Positive for a cycle, negative for a path, counting maximum pairs.
# An isolated vertex may always be completed to a loop.
TYPES = ((1, 1, 1, 1), (2, 1, 1), (2, 2), (3, 1), (4,),
         (-2, 1, 1), (-2, -2), (-2, 2), (-3, 1), (-4,))
CASES = tuple(f"EarlyMax-{i+1}" for i in range(len(TYPES)))


def prefix(lengths):
    """Lengths count pairs of first maxima. Negative denotes an open path."""
    m = sum(map(abs, lengths))
    edges = []
    cursor = 0
    for size in lengths:
        for i in range(abs(size)):
            if i + 1 < abs(size) or size > 0:
                edges.append((cursor + 2*i+1, cursor + 2*((i+1) % abs(size))))
        cursor += 2 * abs(size)
    names = [None] * (2*m)
    for i, (a, b) in enumerate(edges):
        names[a] = i
        names[b] = 2*m - len(edges) + i
    free = iter(range(len(edges), 2*m - len(edges)))
    first = tuple(sorted((a if a is not None else next(free), 2*m+i)
                         for i, a in enumerate(names)))
    second = tuple([(i, 2*m - len(edges)+i) for i in range(len(edges))] +
                   [(2*m+i, 3*m+i) for i in range(m)])
    # Place the two maximum ports of vertex i on wires 2*m+i and 3*m+i.
    first = tuple((a, 2*m+(b-2*m)//2 + (b % 2)*m) for a, b in first)
    return first, second


def propagate(f, x):
    l, r = window(x, f.n)
    states = {i: (1 if x >> i & 1 else -1) for i in range(f.n)}
    for t in range(f.d):
        after = states.copy()
        for i in range(l, r):
            after[i] = f.var()
            f.add(-states[i], after[i], *f.route(t, i, range(i+1, r)))
            f.add(states[i], -after[i], *f.route(t, i, range(l, i)))
        for i, j in combinations(range(l, r), 2):
            g = f.edge(t, i, j)
            a, b, p, q = states[i], states[j], after[i], after[j]
            f.add(-g, -p, a)
            f.add(-g, -p, b)
            f.add(-g, p, -a, -b)
            f.add(-g, q, -a)
            f.add(-g, q, -b)
            f.add(-g, -q, a, b)
            f.add(-g, -p, q)
        states = after
    return states


def constrain(f, x, k):
    states = propagate(f, x)
    for i in range(f.n):
        f.add(states[i] if i >= k else -states[i])


def early_tree(sizes, depth):
    first, second = prefix(sizes)
    n = 2*len(first)
    m = n // 4
    require(m in (2, 4) and depth >= n.bit_length()-1, "unhandled width or depth")
    f = Selection(n, depth-2, False)
    live = list(range(n-m, n))
    roots = list(matchings(live))
    for a in live:
        f.add(*[f.edge(0, a, b) for b in live if a != b])
    if m == 4:
        for row in roots:
            if len(row) == 2:
                (_, i), (_, j) = row
                f.add(*[-f.edge(0, a, b) for a, b in row], f.edge(1, i, j))
    for t in range(m.bit_length()-1, f.d):
        for i in range(n-1):
            f.add(-f.edge(t, i, n-1))
    return f, (first, second)


def formula(sizes, depth):
    f, (first, second) = early_tree(sizes, depth)
    n = f.n
    m = n//4
    k = n-m
    tests = {x for x in outputs(n, (first, second)) if x.bit_count() == m}
    for x in sorted(tests, key=lambda w: (window(w, n)[1]-window(w, n)[0], w)):
        constrain(f, x, k)
    return f, tuple(range(n)), len(tests)


def instance(name):
    return formula(TYPES[CASES.index(name)], 6)


def components(m, row):
    """Retain the number of edges even in the presence of loops or doubles."""
    edges = [(i//2, j//2) for i, j in row]
    labels = list(range(m))
    for i, j in edges:
        a, b = labels[i], labels[j]
        labels = [a if k == b else k for k in labels]
    parts = []
    for k, size in Counter(labels).items():
        count = sum(labels[i] == k for i, j in edges)
        require(count in (size-1, size), "wrong graph type")
        parts.append(size if size == 1 or count == size else -size)
    return tuple(sorted(parts))


def image(n, rows, weight):
    states = {x for x in range(1 << n) if x.bit_count() == weight}
    for row in rows:
        for a, b in row:
            i, j = 1 << a, 1 << b
            states = {x ^ (i | j) if x & i and not x & j else x for x in states}
    return states


def audit():
    for sizes in ((1, 1), (2,), (-2,)):
        stem = prefix(sizes)
        _, _, count = formula(sizes, 3)
        require(count == len(image(8, stem, 2)), "small level")
        tries = 0
        for row in matchings(list(range(8))):
            if (6, 7) not in row:
                continue
            tries += 1
            require(len(image(8, stem + (row,), 2)) > 1, "three-step separator")
        require(tries == 76, "short matching count")
    found = Counter(components(4, row) for row in matchings(list(range(8))))
    require(sum(found.values()) == 764 and len(found) == len(TYPES) and
            set(found) == {tuple(sorted(parts)) for parts in TYPES}, "uncovered type")
    for parts in TYPES:
        stem = prefix(parts)
        names = {a: 2*((b-8) % 4) + (b >= 12) for a, b in stem[0]}
        edges = [(names[i], names[j]) for i, j in stem[1] if j < 8]
        require(components(4, edges) == tuple(sorted(parts)), "wrong representative")
        require(image(16, stem, 4) == {x for x in outputs(16, stem) if x.bit_count() == 4},
                "direct prefix mismatch")
    rows = network("EarlyMax", 16, 7)
    require(image(16, rows[:4], 1) == {1 << 15}, "late maximum")
    require(image(16, rows[:6], 4) == {61440, 55296}, "two-state slice")
    require(all(x & 0xf800 == 0xf800 for x in image(16, rows[:6], 8)),
            "a high candidate leaves the upper half")
    require(image(16, rows, 4) == {61440}, "failed upper bound")
    print("Early maximum: 764 matchings checked, two states at six, separation at seven.",
          flush=True)
