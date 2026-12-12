"""Verify the binary cube cover of the fourth power of the seven-cycle."""
from collections import Counter
from itertools import product

TRIPLES = """
010 012 063 130 150 155 210 212 215
235 243 263 400 402 415 431 433 435
450 452 465 614 630 632 634 650 665
""".split()


def related(a, b):
    return all((i - j) % 7 in (0, 1, 6) for i, j in zip(a, b, strict=True))


def check(ok):
    if not ok:
        raise ValueError("invalid cover")


def main():
    bases = [(0, *map(int, t)) for t in TRIPLES]
    starts = {tuple((x + i) % 7 for x in s) for s in bases for i in range(7)}
    check(len(starts) == 189)
    cubes = [[tuple((x + b) % 7 for x, b in zip(s, delta, strict=True))
              for delta in product(range(2), repeat=4)] for s in starts]
    for cube in cubes:
        check(len(set(cube)) == 16)
        check(all(related(u, v) for u in cube for v in cube))
    counts = Counter(p for cube in cubes for p in cube)
    check(set(counts) == set(product(range(7), repeat=4)))
    check(Counter(counts.values()) == {1: 1778, 2: 623})
    print("189 cliques cover all 2401 vertices. 1778 covered once, 623 twice.")


if __name__ == "__main__":
    main()
