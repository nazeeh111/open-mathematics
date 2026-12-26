"""Independent local counting, stress tests and deliberate corruptions."""

from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, pairwise, product

from make import chain, tree
from verify import check_solid, inspect


def cell(word):
    return frozenset(word)


def faces(t):
    return [t - {v} for v in t]


def incidence(size):
    """Only use face multiplicities. This is a relaxation of geometric filling."""
    old = list(map(cell, ["0235", "0345", "0125"][:size]))
    ports = list(map(cell, ["125" if size == 3 else "025", "235", "345", "045"]))
    outer = Counter(f for t in old for f in faces(t))
    wall = {f for f, c in outer.items() if c == 1}
    assert set(ports) <= wall
    pool = [
        cell(t)
        for t in combinations(sorted(set().union(*old)), 4)
        if not cell("035") <= cell(t)
    ]
    candidates = []
    crossing = []
    for flags in product([0, 1], repeat=len(pool)):
        T = {t for flag, t in zip(flags, pool) if flag}
        # This branch of the proof charges every old cell in the region.
        if not T.isdisjoint(old):
            continue
        counts = Counter(f for t in T for f in faces(t))
        if any(counts[f] != 1 for f in wall):
            continue
        if any(n != 2 for f, n in counts.items() if f not in wall):
            continue
        candidates.append(T)

        def routes(a, b, unused, T=T):
            (start,) = [t for t in T if ports[a] <= t]

            def extend(t, part):
                if ports[b] <= t:
                    yield part
                    return
                for q in unused - set(part):
                    if len(q & t) == 3:
                        yield from extend(q, part + [q])

            if start in unused:
                yield from extend(start, [start])

        # Each path has one contact on each side.
        for i, j in [(2, 3), (3, 2)]:
            for left in routes(0, i, T):
                for right in routes(1, j, T - set(left)):
                    if len(left) + len(right) == len(T):
                        crossing.append((T, left, right))
    assert len(candidates) == (1 if size == 2 else 4)
    assert len(crossing) == size - 2
    if size == 3:
        T, left, right = crossing[0]
        assert left == list(map(cell, ["1245", "1234", "0123", "0134", "0145"]))
        assert right == [cell("2345")]
    print(
        size,
        "old cells",
        len(candidates),
        "incidence solutions",
        len(crossing),
        "crossing traversals",
    )


def turn():
    """The alternative exit in Lemma 2.2 on six rational points."""
    rows = {
        "p": [0, 0, 0, 1],
        "a": [1, 0, 0, 1],
        "x": [0, 1, 0, 1],
        "b": [0, 0, 1, 1],
        "w": [1, 1, -1, 2],
        "y": [4, -1, 4, 12],
    }

    def segment(t, v):
        def point(s, i):
            return Q(rows[s][i], rows[s][3])

        return tuple((1 - t) * point("w", i) + t * point(v, i) for i in range(3))

    for t, end, zero in [(Q(1, 3), "b", 2), (Q(6, 7), "y", 1)]:
        z = segment(t, end)
        assert 0 < t < 1 and z[zero] == 0
        assert all(c > 0 for i, c in enumerate(z) if i != zero) and sum(z) < 1

    def walls(groups):
        return check_solid(rows, [cell(s) for s in groups.split()])

    old = walls("pawx paxb paby")
    assert old == walls("awxb pawb pwxb paby")
    assert old == walls("pway pwxb awxb awby pwby")
    for route, a, b in [("pway", "pwa", "pay"), ("pwxb awxb awby pwby", "pxb", "pby")]:
        r = list(map(cell, route.split()))
        assert cell(a) <= r[0] and cell(b) <= r[-1]
        assert all(len(x & y) == 3 for x, y in pairwise(r))
    print("turn verified at parameters 1/3 and 6/7")


def stress():
    for gap in (4, 5):
        for word in product((3, 4), repeat=3):
            inspect(tree([(c, []) for c in word], gap=gap))
    print("16 three-branch trees with gaps 4 and 5")
    count = 0
    for costs in product((3, 4), repeat=2):
        for mask in range(8):
            inspect(
                chain([4, 5, 4], list(costs), [j for j in range(3) if mask >> j & 1])
            )
            count += 1
    print(count, "chains with varying prices and flat facets")


def reject():
    good = chain([4, 4], [4], [0])
    inspect(good)

    def mutate(data, k):
        if k == 0:
            data["seams"][0][2] = 3
        if k == 1:
            data["prescribed"].reverse()
        if k == 2:
            data["path"].pop()
        if k == 3:
            data["cycle"][1] = data["cycle"][0]
        if k == 4:
            data["points"]["d2"][-1] += 1
        if k == 5:
            data["old"][1] = data["old"][0]

    for k in range(6):
        bad = deepcopy(good)
        mutate(bad, k)
        try:
            inspect(bad)
        except AssertionError:
            continue
        raise AssertionError(("bad data accepted", k))
    print("6 corruptions rejected")


if __name__ == "__main__":
    incidence(2)
    incidence(3)
    turn()
    reject()
    stress()
