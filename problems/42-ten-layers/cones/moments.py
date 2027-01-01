"""Recover the entire oriented prefix from signs of pair correlations.

Only inspect() sees the comparisons. The decoder gets ternary signs, the
width, and depth. It returns the gate wiring with labels replaced by sets
of input coordinates. Direct reconstruction of the diagram is separate.
"""
from collections import defaultdict
from itertools import combinations

from openings import require


def inspect(n, layers):
    full = (1 << (1 << n)) - 1
    base = []
    for i in range(n):
        block = 1 << i
        repeat = full // ((1 << (2*block))-1)
        base.append(((1 << block)-1) * repeat << block)
    values = base[:]
    for row in layers:
        for i, j in row:
            values[i], values[j] = values[i] & values[j], values[i] | values[j]
    parity = {(i, j): base[i] ^ base[j] for i, j in combinations(range(n), 2)}
    result = []
    for y in values:
        mass = y.bit_count()
        signs = {}
        for pair, unequal in parity.items():
            value = mass - 2 * (y & unequal).bit_count()
            if value:
                signs[pair] = 1 if value > 0 else -1
        result.append(signs)
    return result


def support(signs):
    return tuple(sorted({v for pair in signs for v in pair}))


def connected(vertices, labels, sign):
    known = {vertices[0]}
    while True:
        old = len(known)
        for (i, j), color in labels.items():
            if color == sign and (i in known or j in known):
                known.update((i, j))
        if len(known) == old:
            return len(known) == len(vertices)


def port(vertices, labels):
    if len(vertices) == 1:
        return vertices, 0
    a = connected(vertices, labels, 1)
    b = connected(vertices, labels, -1)
    require(a != b, "no unique root")
    return vertices, int(b)  # 0 is the minimum output


def decode(n, depth, records):
    circuit = {}
    live = list(records)
    outputs = [port(support(r), r) for r in live]
    for t in range(depth, 0, -1):
        gates = defaultdict(dict)
        for labels in live:
            sites = support(labels)
            require(len(sites) == 1 << t, "wrong cone")
            require(set(labels) == set(combinations(sites, 2)), "incomplete sign list")
            _, direction = port(sites, labels)
            require(direction not in gates[sites], "duplicate site")
            gates[sites][direction] = labels
        require(len(gates)*2 == n, "missing gate")
        live = []
        for sites, signs in gates.items():
            require(set(signs) == {0, 1}, "unpaired outputs")
            low, high = signs[0], signs[1]
            # Opposite signs occur exactly on pairs that cross the split.
            a = {sites[0]}
            for j in sites[1:]:
                p = sites[0], j
                if low[p] == high[p]:
                    a.add(j)
            require(2*len(a) == len(sites), "bad split")
            for (i, j), c in low.items():
                if (i in a) != (j in a):
                    require((c, high[i, j]) == (1, -1), "inconsistent cross pair")
                else:
                    require(c == high[i, j], "inconsistent internal pair")
            inputs = []
            for side in (a, set(sites)-a):
                vertices = tuple(sorted(side))
                record = {p: low[p] for p in combinations(vertices, 2)}
                inputs.append(port(vertices, record))
                live.append(record)
            circuit[sites] = sorted(inputs)
    require(len(live) == n and not any(live), "wrong number of leaves")
    return circuit, outputs


def direct(n, layers):
    endpoints = [((i,), 0) for i in range(n)]
    expected = {}
    for row in layers:
        for i, j in row:
            sites = tuple(sorted(endpoints[i][0] + endpoints[j][0]))
            require(sites not in expected and len(set(sites)) == len(sites), "collision")
            expected[sites] = sorted((endpoints[i], endpoints[j]))
            endpoints[i], endpoints[j] = (sites, 0), (sites, 1)
    return expected, endpoints


def check(n, layers):
    raw = inspect(n, layers)
    actual = decode(n, len(layers), raw)
    require(actual == direct(n, layers), "incorrect recovered wiring")
    return raw
