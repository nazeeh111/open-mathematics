"""A four-connected general-position hull excluding chronological placing.
Use Python 3.10+ next to interval34-witness.txt. The program also checks
a two-ended placing witness and a pulling path on exactly the same points.
"""

from ast import literal_eval
from collections import Counter
from functools import lru_cache
from itertools import combinations, pairwise, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")


def fixture():
    axes = [[z * int(i == j) for i in range(3)] for j in range(3) for z in (1, -1)]
    points = [tuple(300000 * t for t in p) for p in axes]
    for f in product((0, 1), (2, 3), (4, 5)):
        for i in f:
            points.append(
                tuple(
                    999 * 101 * sum(axes[j][k] for j in f)
                    + 150 * sum(axes[j][k] for j in f if i != j)
                    for k in range(3)
                )
            )
    allpts = [tuple(2 * 10**6 * t for t in p) for p in points]
    for a, b in product((0, 1), (2, 3)):
        allpts.append(
            tuple(
                (10**6 + 1) * (v + w) for v, w in zip(points[a], points[b], strict=True)
            )
        )
    return [
        tuple(c * 10**18 + i ** (j + 1) for j, c in enumerate(v))
        for i, v in enumerate(allpts)
    ]


def init():
    x = fixture()
    full = (1 << len(x)) - 1
    signs = {}
    for t in combinations(range(len(x)), 3):
        a, b, c = (x[i] for i in t)
        u, v, w = (i - j for i, j in zip(b, a))
        r, s, h = (i - j for i, j in zip(c, a))
        normal = v * h - w * s, w * r - u * h, u * s - v * r
        values = [sum(k * (i - j) for k, i, j in zip(normal, p, a)) for p in x]
        assert values.count(0) == 3
        signs[t] = tuple(
            sum(1 << i for i, q in enumerate(values) if z * q > 0) for z in (-1, 1)
        )
    boundary = frozenset(f for f, row in signs.items() if 0 in row)
    assert len(boundary) == 64 and len(set().union(*boundary)) == 34
    adj = {j: set().union(*(t for t in boundary if j in t)) - {j} for j in range(34)}
    for removed in combinations(range(34), 3):
        support = set(range(34)) - set(removed)
        seen = {min(support)}
        while True:
            bigger = seen.union(*(adj[v] for v in seen)) & support
            if bigger == seen:
                break
            seen = bigger
        assert seen == support
    return full, signs, boundary


def deletion(full, signs, boundary):
    sizes = Counter()
    attempted = Counter()

    @lru_cache(None)
    def visit(mask, faces, anchor):
        depth = 34 - mask.bit_count()
        sizes[depth] += 1
        if mask.bit_count() == 4:
            return True
        for a in anchor or range(34):
            attempted[depth] += 1
            left = mask ^ (1 << a)
            star = {t for t in faces if a in t}
            ring = sorted(set().union(*star) - {a})
            cap = []
            for f in combinations(ring, 3):
                positive, negative = signs[f]
                if not left & (positive if positive >> a & 1 else negative):
                    cap.append(f)
            assert len(cap) == len(ring) - 2
            # Enumerate orders through the little tree by actual adjacency.
            links = {f: [g for g in cap if len(set(f) & set(g)) == 2] for f in cap}
            assert sum(map(len, links.values())) == 2 * (len(cap) - 1)
            if any(len(row) > 2 for row in links.values()):
                continue
            for tip in cap:
                if len(links[tip]) > 1 or not set(anchor) <= {a, *tip}:
                    continue
                order = [tip]
                while len(order) < len(cap):
                    (g,) = (f for f in links[order[-1]] if f not in order)
                    order.append(g)
                if visit(left, (faces - star) | set(cap), order[-1]):
                    return True
        return False

    assert not visit(full, boundary, ())
    print(
        "No chronological path. States per deletion depth",
        dict(sizes),
        "attempted deletions",
        dict(attempted),
        flush=True,
    )


def verify_pull(boundary, apex, path):
    candidates = sorted(f for f in boundary if apex not in f)
    walk = [frozenset((*candidates[j], apex)) for j in path]
    assert sorted(path) == list(range(len(candidates)))
    assert all(len(u & v) == 3 for u, v in pairwise(walk))
    count = Counter(tuple(f) for cell in walk for f in combinations(sorted(cell), 3))
    assert set(count.values()) == {1, 2}
    assert {f for f, q in count.items() if q == 1} == boundary
    print("Pulling witness", apex, len(walk), "cells", flush=True)


def interval(instance):
    _full, signs, _boundary = instance
    order, cells = literal_eval(
        Path(__file__).with_name("interval34-witness.txt").read_text()
    )
    assert sorted(order) == list(range(34))
    walk = [frozenset(t) for t in cells]
    assert len(walk) == len(set(walk)) == 88
    assert all(len(u & v) == 3 for u, v in pairwise(walk))
    have = set(order[:4])
    expected = {frozenset(have)}
    for j in range(4, 35):
        if j > 4:
            x = order[j - 1]
            bits = sum(1 << i for i in have)
            for f in combinations(sorted(have), 3):
                a, b = signs[f]
                if not bits & (a if a >> x & 1 else b):
                    expected.add(frozenset(f + (x,)))
            have.add(x)
        at = [i for i, t in enumerate(walk) if t <= have]
        assert {walk[i] for i in at} == expected
        assert at == list(range(min(at), max(at) + 1))
    print(
        "Two-ended placing witness",
        len(walk),
        "cells, all 31 prefixes verified",
        flush=True,
    )


if __name__ == "__main__":
    instance = init()
    deletion(*instance)
    verify_pull(
        instance[-1],
        0,
        [
            17,
            19,
            18,
            45,
            40,
            14,
            15,
            42,
            49,
            22,
            23,
            21,
            20,
            48,
            4,
            5,
            7,
            6,
            2,
            3,
            10,
            11,
            9,
            8,
            50,
            32,
            33,
            35,
            34,
            51,
            43,
            27,
            26,
            41,
            47,
            30,
            31,
            29,
            28,
            46,
            37,
            24,
            25,
            39,
            1,
            0,
            38,
            13,
            12,
            16,
            44,
            36,
        ],
    )

    interval(instance)
