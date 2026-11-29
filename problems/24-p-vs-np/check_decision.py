"""Exact finite checks, evaluating the actual clauses on Boolean assignments."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod


def violations(clauses, bits):
    return [all(bits[abs(lit) - 1] != (lit > 0) for lit in clause)
            for clause in clauses]


def path_values(k, left, right):
    clauses = [(1 if left else -1,)]
    clauses.extend((-i, i + 1) for i in range(1, k + 1))
    clauses.append((k + 1 if right else -k - 1,))
    assert len(set(clauses)) == k + 2
    assert set(Counter(abs(lit) for c in clauses for lit in c).values()) == {2}
    return [violations(clauses, bits) for bits in product(range(2), repeat=k + 1)]


def weighted(rows, weights):
    return sum(prod(w for hit, w in zip(row, weights) if hit) for row in rows)


def histogram_product(rows_a, rows_b):
    a, b = (Counter(map(sum, rows)) for rows in (rows_a, rows_b))
    return [sum(a[i] * b[j-i] for i in a) for j in range(max(a) + max(b) + 1)]


def check_paths():
    for k in range(1, 10):
        a, b, c, d = (path_values(k, s, t) for s, t in product(range(2), repeat=2))
        yes, no = histogram_product(a, d), histogram_product(b, c)
        assert (yes[0], no[0]) == (1, 0)
        for j in range(k + 3):
            diff = sum(comb(i, j) * v for i, v in enumerate(yes))
            diff -= sum(comb(i, j) * v for i, v in enumerate(no))
            assert diff == (0 if j < k + 2 else 4 * (-1)**j)
        for omitted in range(-1, k + 2):
            weights = [1 if i == omitted else i + 2 for i in range(k + 2)]
            actual = weighted(a, weights)*weighted(d, weights) - weighted(b, weights)*weighted(c, weights)
            expected = (1 - weights[0]**2)*(1 - weights[-1]**2)*prod(1-z for z in weights[1:-1])
            assert actual == expected


def check_cycles():
    for n in range(3, 8):
        for polarity in (0, 1):
            clauses = []
            for i in range(n):
                a, b = i + 1, (i + 1) % n + 1
                clauses.extend([(a, b), (-a, -b)] if i == 0 and polarity
                               else [(-a, b), (a, -b)])
            histogram = Counter(sum(violations(clauses, x)) for x in product(range(2), repeat=n))
            for j in range(n + 1):
                assert histogram[j] == (2 * comb(n, j) if j % 2 == polarity else 0)


def check_amplification():
    for formula, is_sat in [([(1,)], True), ([(1,), (-1,)], False)]:
        soft = sum(Fraction(1, 2)**sum(violations(formula * 5, [x])) for x in (0, 1))
        assert (soft >= 1) if is_sat else (soft <= Fraction(1, 16))
    # Directly sum a guarded equality before and after a mismatch.
    for x, y in product(range(2), repeat=2):
        clauses = [(a, b, sign*h) for a,b,h in [(-1, 2, 3), (-2, 1, 4)]
                   for sign in (-1, 1)]
        value = sum(Fraction(1, 2)**sum(violations(clauses, [x, y, *guards]))
                    for guards in product(range(2), repeat=2))
        assert value == (4 if x == y else 2)


def check_distinct_reduction():
    # Compile the reductions on both decision outcomes and contract each private
    # guard pair exactly before summing over the remaining Boolean variables.
    for source, sat in [([(1,)], True), ([(1,), (-1,)], False)]:
        n = 1
        owners, main = [], []
        for clause in source * (n + 6):
            clone = []
            for lit in clause:
                owners.append(abs(lit))
                index = n + len(owners)
                clone.append(index if lit > 0 else -index)
            main.append(tuple(clone))
        q = len(owners)
        repeats = n + q + 6
        next_guard = n + q
        guarded = []
        for clone, owner in enumerate(owners, n + 1):
            for implication in [(-clone, owner), (-owner, clone)]:
                for _ in range(repeats):
                    next_guard += 1
                    guarded.extend([(*implication, next_guard), (*implication, -next_guard)])
        clauses = main + guarded
        assert len(set(tuple(sorted(c)) for c in clauses)) == len(clauses)
        assert all(len(set(map(abs, c))) == len(c) <= 3 for c in clauses)
        # Paired guards have opposite signs and occur exactly twice.
        contracted = Counter()
        for left, right in zip(guarded[::2], guarded[1::2]):
            assert left[:-1] == right[:-1] and left[-1] == -right[-1]
            contracted[left[:-1]] += 1
        assert len(set(c[-1] for c in guarded[::2])) == 2 * q * repeats
        energies = Counter()
        for bits in product(range(2), repeat=n + q):
            energy = sum(violations(main, bits))
            energy += sum(count for clause, count in contracted.items()
                          if all(bits[abs(lit)-1] != (lit > 0) for lit in clause))
            energies[energy] += 1
        normalized = sum(count * Fraction(1, 2)**energy for energy, count in energies.items())
        assert (normalized >= 1) if sat else (normalized <= Fraction(1, 32))


if __name__ == "__main__":
    check_paths()
    check_cycles()
    check_amplification()
    check_distinct_reduction()
    print("Path lengths 1–9, cycle lengths 3–7, replication, guarded equality and compiled distinct-clause reductions passed.")
