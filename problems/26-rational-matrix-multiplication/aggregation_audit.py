"""Audit simultaneous independence of Strassen outer block summands over Q."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

# ABC convention: C is the output, with entries ordered 11, 12, 21, 22.
U = (
    (1, 0, 0, 1), (0, 0, 1, 1), (1, 0, 0, 0), (0, 0, 0, 1),
    (1, 1, 0, 0), (-1, 0, 1, 0), (0, 1, 0, -1),
)
V = (
    (1, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, -1), (-1, 0, 1, 0),
    (0, 0, 0, 1), (1, 1, 0, 0), (0, 0, 1, 1),
)
W = (
    (1, 0, 0, 1), (0, 0, 1, -1), (0, 1, 0, 1), (1, 0, 1, 0),
    (-1, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 0),
)


def rank(rows):
    basis = {}
    for row in rows:
        row = list(map(Fraction, row))
        for col in range(len(row)):
            val = row[col]
            if not val:
                continue
            if col not in basis:
                basis[col] = [entry / val for entry in row]
                break
            row = [entry - val * pivot for entry, pivot in zip(row, basis[col])]
    return len(basis)


def main():
    for a, b, c in product(range(4), repeat=3):
        expected = int(a % 2 == b // 2 and c == 2 * (a // 2) + b % 2)
        actual = sum(u[a] * v[b] * w[c] for u, v, w in zip(U, V, W))
        assert actual == expected, (a, b, c)
    dependent_triples = []

    for size in range(1, 8):
        profiles = Counter()
        for indices in combinations(range(7), size):
            profile = tuple(rank(factor[i] for i in indices) for factor in (U, V, W))
            profiles[profile] += 1
            if size == 3 and profile != (3, 3, 3):
                dependent_triples.append(tuple(i + 1 for i in indices))
        print(size, profiles[size, size, size], sorted(profiles.items()))
    assert len(dependent_triples) == 9
    assert all(indices[0] == 1 for indices in dependent_triples)
    print("Dependent triples:", dependent_triples)


if __name__ == "__main__":
    main()
