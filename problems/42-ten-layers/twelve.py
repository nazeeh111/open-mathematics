"""Sparse restrictions and remaining two-layer prefixes for single outputs on 12 keys."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations

from filters import network, reflect, representatives
from projections import apply, dual, free, read, require, sorts
from selection import Selection
from suffix import chain, outputs, relabel, window

# A rank and a matching, with indices starting at zero for wires.
FIRST = ((0, 1), (2, 3), (4, 5))
SMALL = (
    (4, ((3, 6), (4, 7))),
    (4, ((1, 6), (2, 7), (4, 8))),
    (4, ((3, 6), (5, 7))),
    (4, ((4, 6), (7, 8))),
    (4, ((0, 6), (2, 7), (4, 8))),
    (4, ((4, 6), (5, 7))),
    (4, ((0, 2), (1, 4), (3, 5))),
    (4, ((2, 6), (4, 7))),
    (4, ((2, 5), (4, 6))),
    (5, ((3, 6), (4, 7), (5, 8))),
    (5, ((1, 6), (3, 7), (5, 8))),
    (5, ((1, 2), (3, 6), (4, 7))),
)
# Rank, one-based filter number, reflection flag.
DIRECT = (
    (4, 1, 0),
    (4, 2, 0),
    (4, 4, 0),
    (4, 5, 0),
    (4, 7, 0),
    (4, 13, 0),
    (4, 17, 0),
    (4, 19, 0),
    (4, 20, 0),
    (4, 22, 0),
    (4, 26, 0),
    (4, 27, 0),
    (4, 30, 0),
    (4, 32, 0),
    (4, 32, 1),
    (4, 33, 0),
    (5, 13, 0),
    (6, 34, 0),
)
SUB = {f"Restrict9-{i}": test for i, test in enumerate(SMALL, 1)}
FULL = {f"Rank12-{rank}-{key}" + ("R" if flip else ""): (rank, key, flip)
        for rank, key, flip in DIRECT}
CASES = tuple(SUB) + tuple(FULL)


@lru_cache(None)
def openings():
    return representatives(12)[1]


def opening(i, flip):
    q = network(openings()[i-1])
    return dual(q, 12) if flip else q


def instance(name):
    if name in SUB:
        rank, row = SUB[name]
        n, prefix = 9, (FIRST, row)
    else:
        rank, i, flip = FULL[name]
        n, prefix = 12, opening(i, flip)
    return formula(n, prefix, rank)


def formula(n, prefix, rank):
    domain = outputs(n, prefix)
    order = chain(domain, n)
    tests = {x for x in relabel(domain, order) if n-x.bit_count() in (rank-1, rank)}
    f = Selection(n, 5, paired=False)
    for x in sorted(tests, key=lambda x: (window(x, n)[1]-window(x, n)[0], x)):
        f.constrain(x, rank-1)
    return f, order, len(tests)


def pin(prefix, indices, lows, n=12):
    """Return the surviving first two layers, and each fixed path at the cut."""
    first, second = prefix
    low = {first[k][0] for k in lows}
    high = {first[k][0] for k in indices if k not in lows}
    live = iter(range(9))
    labels = [-1 if i in low else 9 if i in high else next(live) for i in range(n)]
    result = []
    for row in (first, second):
        gates = []
        for i, j in row:
            a, b = sorted((labels[i], labels[j]))
            if 0 <= a and b < 9:
                gates.append((a, b))
            labels[i], labels[j] = a, b
        result.append(tuple(sorted(gates)))
    require(sorted(j for j in labels if 0 <= j < 9) == list(range(9)), "lost live key")
    return tuple(result), labels


def lookup(cases=SMALL):
    """All isomorphisms of the three first pairs and three raw keys."""
    hits = {}
    for rank, row in cases:
        require(tuple(sorted(row)) == row and
                len(set(sum(row, ()))) == 2*len(row) and
                all(0 <= a < b < 9 and (a, b) not in FIRST for a, b in row),
                "invalid sparse matching")
        for p in permutations(range(3)):
            for free_perm in permutations(range(6, 9)):
                for flip in (0, 1):
                    dest = tuple(2*j+(k ^ flip) for j in p for k in range(2))+free_perm
                    sample = tuple(sorted(tuple(sorted((dest[a], dest[b]))) for a, b in row))
                    needed = 10-rank if flip else rank
                    hits[needed, sample] = rank, row
    return hits


def classify(target, prefix, image, hits, n=12):
    for indices in combinations(range(n//2), n-9):
        for count in range(n-8):
            r = target-count
            if not 4 <= r <= 6:
                continue
            for low in combinations(indices, count):
                (first, second), labels = pin(prefix, indices, low, n)
                require(len(first) == 3, "wrong surviving first matching")
                base = sum(first, ()) + free(first, 9)
                row = tuple(sorted(tuple(sorted((base.index(a), base.index(b))))
                                   for a, b in second if (a, b) not in first))
                if (r, row) not in hits:
                    continue
                # Also verify the actual domain, including every extreme.
                for x in outputs(9, (first, second)):
                    y = sum((int(j == 9) if j in (-1, 9) else (x >> j & 1)) << i
                            for i, j in enumerate(labels))
                    require(y in image, "incomplete restricted image")
                return True
    return False


def audit():
    require(len(SUB) == 12 and len(FULL) == 18, "wrong selector coverage list")
    example = read(12)
    require(len(example) == 8 and sorts(12, example), "depth-eight upper bound")
    hits = lookup()
    rest = set()
    counts = Counter()
    for i, key in enumerate(openings(), 1):
        for flip in (0, 1):
            if flip and reflect(key) == key:
                continue
            q = opening(i, flip)
            image = outputs(12, q)
            for rank in (4, 5, 6):
                if classify(rank, q, image, hits):
                    counts[rank] += 1
                else:
                    rest.add((rank, i, flip))
    require(counts == {4: 54, 5: 69, 6: 69} and rest == set(DIRECT),
            "uncovered twelve-wire rank or prefix")
    print("Twelve wires, 210 rank and opening tests, 192 restrictions, "
          "18 direct instances.", flush=True)


if __name__ == "__main__":
    audit()
