"""Coverage of all single-rank tests on eleven inputs for ranks 4, 5 and 6."""
from collections import Counter
from functools import lru_cache

from filters import network, reflect, representatives
from projections import dual, read, require, sorts
from suffix import outputs
import twelve

# Two further restrictions to three pairs and three isolated inputs.
EXTRA = (
    (5, ((1, 6), (3, 7), (4, 8))),
    (5, ((1, 2), (3, 6), (5, 7))),
)
DIRECT = (
    (4, 1, 0),
    (4, 1, 1),
    (4, 2, 0),
    (4, 4, 1),
    (4, 5, 0),
    (4, 5, 1),
    (4, 6, 0),
    (4, 6, 1),
    (4, 7, 1),
    (4, 8, 0),
    (4, 8, 1),
    (4, 9, 0),
    (4, 10, 0),
    (4, 10, 1),
    (4, 11, 0),
    (4, 11, 1),
    (4, 12, 0),
    (4, 12, 1),
    (4, 13, 0),
    (4, 14, 0),
    (4, 15, 1),
    (4, 16, 0),
    (4, 17, 0),
    (4, 18, 0),
    (4, 19, 0),
    (4, 19, 1),
    (4, 20, 0),
    (4, 21, 0),
    (4, 21, 1),
    (4, 23, 0),
    (4, 23, 1),
    (4, 24, 0),
    (4, 25, 1),
    (4, 26, 1),
    (4, 32, 0),
    (4, 32, 1),
    (4, 33, 0),
    (4, 33, 1),
    (4, 34, 0),
    (4, 34, 1),
    (4, 35, 0),
    (4, 35, 1),
    (4, 36, 0),
    (4, 36, 1),
    (4, 37, 0),
    (4, 38, 0),
    (4, 38, 1),
    (4, 39, 0),
    (4, 39, 1),
    (4, 41, 0),
    (4, 41, 1),
    (4, 42, 0),
    (4, 42, 1),
    (4, 43, 1),
    (4, 44, 1),
    (4, 45, 0),
    (4, 45, 1),
    (4, 46, 0),
    (4, 46, 1),
    (4, 47, 1),
    (4, 48, 0),
    (4, 48, 1),
    (6, 13, 0),
    (6, 20, 0),
)
SUB = {f"Restrict9-{i}": test for i, test in enumerate(EXTRA, 13)}
FULL = {f"Rank11-{rank}-{key}" + ("R" if flip else ""): (rank, key, flip)
        for rank, key, flip in DIRECT}
CASES = tuple(SUB) + tuple(FULL)


@lru_cache(None)
def openings():
    return representatives(11)[1]


def opening(i, flip):
    q = network(openings()[i-1])
    return dual(q, 11) if flip else q


def instance(name):
    if name in SUB:
        rank, row = SUB[name]
        return twelve.formula(9, (twelve.FIRST, row), rank)
    rank, i, flip = FULL[name]
    return twelve.formula(11, opening(i, flip), rank)


def audit():
    require(len(SUB) == 2 and len(FULL) == 64, "wrong eleven-wire list")
    example = read(11)
    require(len(example) == 8 and sorts(11, example), "depth-eight upper bound")
    hits = twelve.lookup(twelve.SMALL + EXTRA)
    rest = set()
    counts = Counter()
    for i, key in enumerate(openings(), 1):
        for flip in (0, 1):
            if flip and reflect(key) == key:
                continue
            q = opening(i, flip)
            image = outputs(11, q)
            for rank in (4, 5, 6):
                if twelve.classify(rank, q, image, hits, 11):
                    counts[rank] += 1
                else:
                    rest.add((rank, i, flip))
    require(counts == {4: 26, 5: 88, 6: 86} and rest == set(DIRECT),
            f"uncovered eleven-wire rank or prefix {counts} {rest ^ set(DIRECT)}")
    print("Eleven wires, 264 rank and opening tests, 200 restrictions, "
          "64 direct instances.", flush=True)


if __name__ == "__main__":
    audit()
