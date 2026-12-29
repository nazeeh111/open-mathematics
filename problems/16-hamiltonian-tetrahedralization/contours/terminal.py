"""Construct the minimum path covers of the unmodified cone."""

from itertools import pairwise

from seed import FACETS
from switches import key

PATCH_12 = (
    4,
    6,
    11,
    9,
    5,
    0,
    2,
    8,
    16,
    17,
    18,
    12,
    14,
    21,
    23,
    24,
    22,
    26,
    28,
    27,
    33,
    36,
    34,
    31,
    32,
    35,
    30,
    29,
    25,
    20,
    19,
    13,
    10,
    7,
    1,
    3,
    15,
)
PATCH_02 = (
    1,
    3,
    2,
    0,
    5,
    9,
    8,
    16,
    15,
    10,
    7,
    4,
    6,
    11,
    12,
    18,
    17,
    20,
    25,
    27,
    28,
    34,
    36,
    33,
    29,
    30,
    35,
    32,
    31,
    26,
    22,
    24,
    23,
    21,
    19,
    13,
    14,
)
PREFIX = [
    (1, 7, 9),
    (2, 7, 9),
    (2, 6, 7),
    (2, 4, 6),
    (4, 6, 8),
    (5, 6, 8),
    (5, 6, 7),
    (1, 5, 7),
    (1, 3, 5),
    (3, 5, 8),
    (3, 8, 10),
    (4, 8, 10),
]


def terminal(labels, right):
    reflection = {1: 2, 2: 1, 3: 4, 4: 3, 5: 6, 6: 5} if right else {}
    stem = [tuple(reflection.get(x, x) for x in t) for t in PREFIX]
    mapping = {0: 3, 1: 4, 2: 10, **{i: i + 8 for i in range(3, 21)}}
    seq = PATCH_02 if right else PATCH_12
    assert sorted(seq) == list(range(37))
    stem.extend(tuple(mapping[i] for i in FACETS[j]) for j in seq)
    path = [key(0, *(labels[v] for v in t)) for t in stem]
    assert {0, labels[2 if right else 1], labels[9]} <= set(path[0])
    assert all(len(set(t) & set(u)) == 3 for t, u in pairwise(path))
    return path


def cover(z):
    blocks = [{int(x): y for x, y in idx.items()} for idx in z["blocks"]]
    paths = []
    for i in range(0, len(blocks), 2):
        v = terminal(blocks[i], True)[::-1]
        if i + 1 < len(blocks):
            v += terminal(blocks[i + 1], False)
        assert all(len(set(t) & set(u)) == 3 for t, u in pairwise(v))
        paths.append(v)
    assert len(paths) == (1 + len(blocks)) // 2
    assert sorted(t for p in paths for t in p) == sorted(key(0, *t) for t in z["disk"])
    return paths
