"""Track coefficients during elimination, then export an elimination-free certificate."""

from collections import Counter
from random import Random
import sys
import cosets as c


def extract():
    assert c.odd
    rng = Random(2049)
    target_word = c.paths[c.I, c.I]
    start = c.coset[c.I] * 256
    target = c.target[start]
    # Low coordinates record provenance. Pivots and stopping tests use only
    # the edge coordinates above this reserved block.
    size = len(c.vertices) + 7000
    mask = (1 << size) - 1
    basis = {}
    descriptions = []

    def reduce(v, insert):
        a, b = v
        while (a | b) >> size:
            i = (a | b).bit_length()
            bit = 1 << (i - 1)
            old = basis.get(i)
            odd = bool(a & bit)
            if old is None or (odd and not old[2]):
                if not insert:
                    raise ValueError("missing pivot")
                if odd and b & bit:
                    b ^= a
                basis[i] = (a, b, odd)
                if not odd and (a >> size):
                    reduce((0, a), True)
                if old is not None:
                    a, b, _ = old
                    continue
                return
            d, e, unit = old
            if not unit:
                b ^= e ^ (a & d)
                a ^= d
            elif not odd:
                b ^= d
            else:
                b ^= e ^ (0 if b & bit else d) ^ (a & d)
                a ^= d
        return (a & mask, b & mask)

    def addrow(v, desc):
        bit = 1 << len(descriptions)
        descriptions.append(desc)
        reduce(((v[0] << size) | bit, v[1] << size), True)

    for x, v in enumerate(c.target):
        addrow(c.add(v, target), ("difference", x, target_word))
    for i in range(7000):
        g = rng.choice(c.bad)
        x = rng.choice(c.vertices)
        w = c.paths[g]
        addrow(c.walk(x, 4 * w), ("bad", x, w))
    # This is a dependence between target and the indicated row multiples.
    # During elimination pure provenance rows may be dropped; that does
    # not invalidate any retained dependence.
    a, b = reduce((target[0] << size, target[1] << size), False)
    coeff = Counter({(start, target_word): 1})
    for i, (kind, x, w) in enumerate(descriptions):
        k = ((a >> i) & 1) + 2 * ((b >> i) & 1)
        if k:
            coeff[x, w] += k
            if kind == "difference":
                coeff[start, target_word] += k
    with open("dependence.tsv", "w") as f:
        print("coefficient", "linear", "base", "word", sep="\t", file=f)
        for (x, w), v in sorted(coeff.items()):
            if v % 4:
                print(
                    v % 4,
                    c.reps[x // 256],
                    x % 256,
                    "".join(map(str, w)),
                    sep="\t",
                    file=f,
                )
    print("retained terms", sum(v % 4 != 0 for v in coeff.values()))


if __name__ == "__main__":
    extract()
