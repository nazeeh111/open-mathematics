"""Fourth matchings after three identical six-wire subcircuits."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from projections import matchings, free, require
from suffix import outputs
from transfer import network

CELL = (((0, 1), (2, 3), (4, 5)), ((0, 4), (1, 2), (3, 5)),
        ((0, 1), (2, 5), (3, 4)))
X = sorted(outputs(6, CELL))
STEM = tuple(tuple((a+i, b+i) for i in (0, 6, 12) for a, b in row) for row in CELL)


@lru_cache(None)
def local(first, second, internal, order_first, order_second):
    """Return the distinct sets of ternary contributions and their multiplicities."""
    result = Counter()
    for row in matchings(range(6)):
        if len(row) != len(internal):
            continue
        free_wires = free(row, 6)
        for a in combinations(free_wires, len(first)):
            b = tuple(i for i in free_wires if i not in a)
            require(len(b) == len(second), "wire count")
            for aa in (permutations(a) if order_first else (a,)):
                for bb in (permutations(b) if order_second else (b,)):
                    powers = [0]*6
                    for (i, j), e in zip(row, internal):
                        powers[i] = powers[j] = 3**e
                    for i, e in zip(aa+bb, first+second):
                        powers[i] = 3**e
                    key = tuple(sorted({sum(c for i, c in enumerate(powers) if x >> i & 1)
                                        for x in X}))
                    result[key] += 1
    return result


def sizes():
    hist = Counter()
    for x, y, z in combinations_with_replacement(range(7), 3):
        internal = (6-x-y, 6-x-z, 6-y-z)
        if any(r < 0 or r % 2 for r in internal):
            continue
        t = iter(range(9))
        ab, ac, bc, a, b, c = [tuple(next(t) for _ in range(r))
                               for r in (x, y, z, *(i//2 for i in internal))]
        # At each bundle of cross edges the lower-numbered block fixes the
        # digit order and the higher-numbered block uses every bijection.
        L = [local(ab, ac, a, False, False), local(ab, bc, b, True, False),
             local(ac, bc, c, True, True)]
        L.sort(key=len)
        factor = len(set(permutations((x, y, z))))
        for A, a1 in L[0].items():
            bits = sum(1 << j for j in A)
            for B, b1 in L[1].items():
                pair = 0
                for j in B:
                    pair |= bits << j
                for C, c1 in L[2].items():
                    mask = 0
                    for j in C:
                        mask |= pair << j
                    hist[mask.bit_count()] += factor*a1*b1*c1
    return hist


def images(row):
    """All relabelings obtained from cell permutations and an involution per cell."""
    tau = (0, 3, 4, 1, 2, 5)
    source = set(X)
    target = {sum((x >> i & 1) << j for i, j in enumerate(tau)) for x in X}
    require(target == source, "bad cell symmetry")
    result = set()
    for blocks in permutations(range(3)):
        for switches in product((False, True), repeat=3):
            p = [6*blocks[c] + (tau[k] if switches[c] else k)
                 for c in range(3) for k in range(6)]
            result.add(tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in row)))
    return result


def audit():
    require(len(X) == 11, "cell size")
    states = outputs(18, STEM)
    require(len(states) == 11**3, "product size")
    result = set()
    for name, up, size, count, drop in (
            ("C456", "cells18", 456, 6, 536),
            ("C488", "alternate18", 488, 6, 496),
            ("C488c", "cyclic18", 488, 2, 496)):
        q = network(up, 18, 11)
        opening = network(name, 18, 4)
        require(q[:3] == opening[:3] == STEM, "wrong opening")
        row = tuple(sorted(opening[3]))
        require(row == tuple(sorted(q[3])) and len(row) == 9, "different fourth layer")
        require(len(outputs(18, opening)) == size, "bad image")
        copies = images(row)
        require(len(copies) == count and not (copies & result), "orbit error")
        result |= copies
        sizes_after_drop = {}
        for h, gate in enumerate(row):
            subrow = row[:h]+row[h+1:]
            sizes_after_drop[gate] = len(outputs(18, STEM+(subrow,)))
        if size == 456:
            require(sizes_after_drop.pop((0, 5)) == 456 and
                    all((x & 1) <= (x >> 5 & 1) for x in states), "repeated comparison")
        require(min(sizes_after_drop.values()) == drop, "wrong omission bound")
    print("The 6, 6 and 2 fourth matchings account for the first two image sizes.")



def family(upper=True):
    """Cover all matchings left after two specified comparisons per block."""
    from inclusions import mappings, witnesses
    from covers import image_after
    fixed = tuple((i+j, i+j+2) for i in (0, 6, 12) for j in (1, 2))
    edges = free(fixed, 18)
    rows = {tuple(sorted(fixed + r)) for r in matchings(edges)}
    require(len(rows) == 76, "end matchings")
    domain = outputs(18, STEM)
    dual = {sum((1 - (x >> i & 1)) << (17-i) for i in range(18)) for x in domain}
    require(domain == dual, "cell reflection")
    maps = mappings("cells", {"Cells": 18, "C488": 18, "C488c": 18}, domain)
    seen = set()
    for row in maps:
        reflected = tuple(sorted((17-j, 17-i) for i, j in row))
        orbit = images(row) | images(reflected)
        require(not (orbit & seen), "duplicate cell orbit")
        seen |= orbit
    require(len(maps) == 17 and seen == rows, "missing cell orbit")
    perfect = Counter()
    for row in rows:
        if len(row) != 9:
            continue
        perfect[len(image_after(domain, row))] += 1
        for edge in fixed:
            sub = tuple(e for e in row if e != edge)
            require(len(image_after(domain, sub)) > 512, "unexpected gate deletion")
    require(perfect == {488: 8, 496: 6, 512: 1}, "cell perfect matching counts")
    if upper:
        witnesses("cell-tails", STEM, rows)
    print("All 76 fourth matchings after the six internal gates, "
          "17 orbits with direct inclusions. Perfect matchings:", dict(perfect))



def main():
    audit()
    family()
    hist = sizes()
    require(sum(hist.values()) == 34459425, "number of matchings")
    entries = sorted(hist.items())[:4]
    require(entries == [(456, 6), (488, 8), (496, 6), (512, 1)], "cell histogram")
    print("Three six-wire blocks, 34459425 perfect matchings:", entries, flush=True)


if __name__ == "__main__":
    main()
