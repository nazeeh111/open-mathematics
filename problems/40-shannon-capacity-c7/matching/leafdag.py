"""Acyclic certificates for joint codes indexed by labels.

Leaves refer to physical five-letter codes. Each positive-length node is
a separated union of products. Negative references represent free groups.
"""

from functools import cache
from itertools import combinations, product
from collections import Counter
from raw import check, times
from verify import physical, histogram, combine


def refined(plan, original):
    spec = plan["refinement"]
    all_codes = {**plan["atoms"]}
    for key, points in spec["additional"].items():
        check(key not in all_codes and type(key) is str, "new leaf name")
        all_codes[key] = points
    geometry = {}
    for key, points in all_codes.items():
        check(
            isinstance(points, list)
            and all(type(z) is int and 0 <= z < 7**5 for z in points),
            "point range",
        )
        geometry[key] = physical(tuple(points))
    tree = spec["nodes"]
    widths = []
    tables = []

    @cache
    def separated(i, j):
        if min(i, j) < 0 or i == j:
            return False
        if i > j:
            return separated(j, i)
        r, s = tree[i], tree[j]
        if widths[i] != widths[j]:
            return False
        if widths[i] == 1:
            return not geometry[r][0] & geometry[s][1]
        return all(
            separated(a, c) or separated(b, d) for (a, b), (c, d) in product(r, s)
        )

    def length(address):
        check(type(address) is int and -9 <= address < len(widths), "earlier factors")
        return widths[address] if address >= 0 else -address

    def get(address):
        return tables[address] if address >= 0 else ({}, {}, {}, {0: 1})

    count = 0
    for node in tree:
        if isinstance(node, str):
            p = histogram(tuple(all_codes[node]))
            h = tuple({1: n} if n else {} for n in p)
            size = 1
        else:
            check(type(node) is list and len(node) > 0, "empty product list")
            shape = {(length(a), length(b)) for a, b in node}
            check(len(shape) == 1, "split")
            size = sum(next(iter(shape)))
            check(size <= 9, "width")
            for (a, b), (c, d) in combinations(node, 2):
                check(separated(a, c) or separated(b, d), "joint product conflict")
                count += 1
            bins = [Counter() for _ in range(4)]
            for a, b in node:
                for i, j in product(range(4), repeat=2):
                    bins[combine(i, j)].update(times(get(a)[i], get(b)[j]))
            h = tuple(dict(z) for z in bins)
        widths.append(size)
        tables.append(h)
    out = {}
    check(len(spec["roots"]) == 9, "root list")
    tests = 0
    for k, root in enumerate(spec["roots"], 1):
        E, baseline = original[k]
        check(
            set(root) == set(baseline)
            and all(length(i) == k and i >= 0 for i in root.values()),
            "root dictionary",
        )
        for x, y in E:
            check(separated(root[x], root[y]), "root edge")
            if x < y:
                tests += 1
        profiles = {x: tables[r] for x, r in root.items()}
        def total(P):
            bins = Counter()
            for z in P:
                bins.update(z)
            return bins

        if not spec.get("reshaped"):
            for x in root:
                check(total(profiles[x]) == total(baseline[x]), "role-summed weights")
        if k == 1:
            check(profiles == baseline, "private seed")
        out[k] = E, profiles
    print(
        "verified refinements",
        len(tree),
        "states",
        count,
        "internal tests",
        tests,
        "root edges",
        flush=True,
    )
    return out
