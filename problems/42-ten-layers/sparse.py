"""Median selection with two gates in the first layer, followed by six layers."""
from functools import lru_cache
from itertools import permutations
from selection import Selection
from projections import apply, matchings, masks, require
from suffix import chain, outputs, relabel, window
from transfer import network

FIRST = ((0, 1), (2, 3))


@lru_cache(None)
def choices(reflect=True):
    """Complete second matchings up to exchanges of pairs and raw wires."""
    transforms = [tuple(2*j + (i ^ dual) for j in p for i in (0, 1)) + raw
                  for p in permutations(range(2))
                  for raw in permutations(range(4, 9))
                  for dual in (0, 1) if reflect or not dual]
    visited = set()
    result = []
    for row in matchings(range(9)):
        if len(row) != 4 or any(e in FIRST for e in row) or row in visited:
            continue
        result.append(row)
        for relabeling in transforms:
            image = tuple(sorted(tuple(sorted((relabeling[i], relabeling[j])))
                                 for i, j in row))
            visited.add(image)
    return result


CASES = tuple(f"Pair9-{j+1}" for j in range(8))


def instance(name):
    possible = choices()
    require(len(possible) == len(CASES), "missing case")
    prefix = FIRST, possible[CASES.index(name)]
    states = outputs(9, prefix)
    order = chain(states, 9)
    words = {x for x in relabel(states, order) if x.bit_count() in (4, 5)}
    f = Selection(9, 5, paired=False)

    def key(x):
        a, b = window(x, 9)
        return b-a, x

    for x in sorted(words, key=key):
        f.constrain(x, 4)
    return f, order, len(words)


def audit():
    require(len(choices()) == 8, "second-layer classification")
    net = network("three-first", 9, 7)
    require(len(net[0]) == 3, "wrong first layer")
    for x in range(512):
        result = apply(net, [(x >> i) & 1 for i in range(9)])
        require(result[4] == (x.bit_count() >= 5), "wrong order statistic")
    print("Eight second-layer cases for two gates. Three gates suffice "
          "for a depth-seven median on nine inputs.")
