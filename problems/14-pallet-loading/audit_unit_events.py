"""Exhaust the binary 4 by 4 offset arrays for local displacement checks."""

from collections import Counter
from itertools import product

from audit_unit_fronts import dissect


def columns(order):
    n = len(order)
    return tuple(tuple(int(i >= order[j]) for j in range(n)) for i in range(n))


def active(A, B):
    """Check the existence of an appropriate blocker at each interior rise."""
    count = 0
    for i in range(len(A) - 1):
        for j in range(1, len(B) - 1):
            if A[i][j] < A[i + 1][j]:
                count += 1
                if not (
                    (A[i][j - 1] and B[j - 1][i] > B[j][i + 1])
                    or (A[i][j + 1] and B[j + 1][i] < B[j][i + 1])
                ):
                    return -1
    return count


def diagonal_bits(A):
    a = b = 0
    for i in range(len(A) - 1):
        for j in range(len(A[0]) - 1):
            a = (a << 1) | int(A[i][j] > A[i + 1][j + 1])
            b = (b << 1) | int(A[i][j + 1] > A[i + 1][j])
    return a, b


def contacts():
    stats = Counter()
    arrays = [columns(order) for order in product(range(5), repeat=4)]
    tested = [(A, *diagonal_bits(A)) for A in arrays]
    for A, a, b in tested:
        for B, c, d in tested:
            stats["monotone"] += 1
            # The transpose exchanges the indices on a diagonal.
            tc = td = 0
            for t in range(9):
                shift = t % 3 * 3 + t // 3
                tc |= ((c >> t) & 1) << shift
                td |= ((d >> t) & 1) << shift
            if a & tc or b & td:
                continue
            stats["disjoint"] += 1
            left = active(A, B)
            bottom = active(B, A)
            if min(left, bottom) < 0:
                continue
            stats["both_moving"] += int(min(left, bottom) > 0)
            dissect(A, B, stats)
    print("Complete small arrays with two offsets per axis", dict(stats))


if __name__ == "__main__":
    contacts()
