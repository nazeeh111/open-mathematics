"""Independent signed counts and disjoint-cube checks on joint input refinements."""

from itertools import product, combinations
from collections import Counter
from cubes import cover, profile, rotate
from marked import RADIX


def measured(plan, baseline):
    if not __debug__:
        raise RuntimeError("assertions required")
    q = plan["refinement"]
    current = dict(plan["atoms"])
    for k, v in q["additional"].items():
        assert k not in current
        current[k] = v
    records = {}
    occupied = {}
    for x, s in current.items():
        occupied[x] = cover(s)
        a = [profile(rotate[w]) for w in s]
        assert all(i or j for i, j in a)
        plus = a.count((True, False))
        minus = a.count((False, True))
        records[x] = (len(s) * RADIX, (plus + minus) * RADIX, (plus - minus) * RADIX)
    dims = {-j: j for j in range(1, 10)}
    values = {-j: (1, 0, 0) for j in range(1, 10)}
    good = set()
    states = q["nodes"]
    ncmp = 0
    # Build the entire pair relation bottom up. Each pair of nodes of
    # equal width is tested, including comparisons unused by the roots.
    for n, node in enumerate(states):
        if isinstance(node, str):
            d = 1
            values[n] = records[node]
        else:
            assert isinstance(node, list) and node
            lengths = set()
            for row in node:
                assert len(row) == 2 and all(type(i) is int and i in dims for i in row)
                lengths.add(tuple(dims[i] for i in row))
            ((dl, dr),) = lengths
            d = dl + dr
            assert d <= 9
            assert all(
                (u, v) in good or (x, y) in good
                for (u, x), (v, y) in combinations(node, 2)
            )
            values[n] = tuple(
                sum(values[x][r] * values[y][r] for x, y in node) for r in range(3)
            )
        for m in range(n):
            if dims[m] != d:
                continue
            ncmp += 1
            if d == 1:
                ok = not (occupied[states[m]] & occupied[node])
            else:
                ok = all(
                    (i, k) in good or (j, l) in good
                    for (i, j), (k, l) in product(states[m], node)
                )
            if ok:
                good.update([(m, n), (n, m)])
        dims[n] = d
    assert len(q["roots"]) == 9
    result = {}
    for k, s in enumerate(q["roots"], 1):
        v, e = baseline[k]
        assert set(s) == set(v) and all(
            type(i) is int and dims[i] == k and i >= 0 for i in s.values()
        )
        rel = {a + b for a, i in s.items() for b, j in s.items() if (i, j) in good}
        assert e <= rel
        tab = {x: values[i] for x, i in s.items()}
        if not q.get("reshaped"):
            assert all(tab[x][0] == v[x][0] for x in tab)
        if k == 1:
            assert tab == v and e == rel
        result[k] = (tab, rel)
    print(
        "all pairs of equal widths",
        ncmp,
        "separated",
        len(good) // 2,
        "nodes by width",
        sorted(Counter(dims[i] for i in range(len(states))).items()),
        flush=True,
    )
    return result
