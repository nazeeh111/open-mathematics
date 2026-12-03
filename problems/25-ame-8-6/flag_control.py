"""Finite affine-plane data for the two-site Bell measurement at dimension eleven."""
from itertools import product
from collections import defaultdict
from math import prod

q = 11
a, c = (1, 2, 3), (4, 5, 8)


def values(p, sites):
    return tuple(sum(coef * t**i for i, coef in enumerate(p)) % q for t in sites)


def main():
    assert (-prod(a)) % q == (-prod(c)) % q == 5
    # For h=0; adding h to the polynomial permutes the finite coordinate labels.
    rows = defaultdict(dict)
    for v1, v2, s in product(range(q), repeat=3):
        p = (5*s % q, v1, v2, s)
        left, right = values(p, a), values(p, c)
        assert right not in rows[left]
        rows[left][right] = s
    groups = defaultdict(list)
    for left, entries in rows.items():
        groups[frozenset(entries)].append(left)
    assert len(groups) == q
    assert len(set.union(*(set(cols) for cols in groups))) == q*q
    for cols, left in groups.items():
        assert len(cols) == len(left) == q
        ref, col = left[0], next(iter(cols))
        for r,k in product(left, cols):
            assert (rows[r][k]-rows[r][col]-rows[ref][k]+rows[ref][col]) % q == 0
    print("11 disjoint 11 by 11 phase blocks of rank one for every measurement outcome")


if __name__ == '__main__':
    main()
