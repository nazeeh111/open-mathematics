"""How a change of cube schedules affects the number of unsorted inputs."""
from collections import Counter
from itertools import product

from projections import apply, errors, masks, require
from rigidity import recursive, schedules
from suffix import outputs
from transfer import network


def one_word(x, n, rows):
    y = apply(rows, [(x >> i) & 1 for i in range(n)])
    return sum(bit << i for i, bit in enumerate(y))


def audit():
    seed = network("rank18", 18, 11)
    improved = network("near18", 18, 11)
    source = outputs(18, seed[:3])
    require(improved[3:] == seed[3:] and outputs(18, improved[:3]) == source,
            "different cut image or suffix")
    bad = []
    for x in source:
        y = one_word(x, 18, seed[3:10])
        if y & ~(y >> 1) & ((1 << 17)-1):
            bad.append(x)
    require((len(source), len(bad)) == (1200, 14), "failure count at cut")
    vectors = []
    for layers in schedules(3):
        if recursive(layers, set(range(8))):
            vectors.append(Counter(one_word(x, 8, layers) for x in range(256)))
    require(len(vectors) == 12 and len({tuple(sorted(t.items())) for t in vectors}) == 9,
            "wrong number of cube distributions")
    counts = Counter()
    for a, b in product(vectors, repeat=2):
        total = sum(a[x & 255]*b[x >> 8 & 255]*(2 if x >> 16 == 2 else 1) for x in bad)
        counts[total] += 1
    require(min(counts) == 104 and counts[104] == 9 and sum(counts.values()) == 144,
            "wrong minimum")
    y = apply(improved[:10], masks(18))
    profile = {i+1: (x & ~z).bit_count() for i, (x, z) in enumerate(zip(y, y[1:])) if x & ~z}
    require(profile == {4: 6, 6: 12, 8: 34, 10: 34, 12: 12, 14: 6}
            and errors(y).bit_count() == 104 and not errors(apply(improved[10:], y)),
            "unexpected residual")
    print("Same seven-layer suffix: 14 failing cut words, at least 104 failing inputs "
          "for this opening, attained by 9 of 144 schedules.", flush=True)
