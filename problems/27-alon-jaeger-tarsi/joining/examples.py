"""Concrete examples and regression checks. No external packages required."""

from itertools import product
from random import Random


def pair(x, y, p=5):
    return sum(a * b for a, b in zip(x, y, strict=True)) % p


def rank(rows, p=5):
    pivots = {}
    for row in rows:
        v = list(row)
        for i, w in pivots.items():
            if v[i]:
                v = [(a - v[i] * b) % p for a, b in zip(v, w, strict=True)]
        if any(v):
            j = next(i for i, x in enumerate(v) if x)
            inv = pow(v[j], -1, p)
            pivots[j] = [(inv * a) % p for a in v]
    return len(pivots)


def accepted(A, x, p=5):
    return all(t % p for t in x) and all(pair(v, x, p) for v in A)


def small():
    rows = list(product(range(5), repeat=2))
    torus = list(product(range(1, 5), repeat=2))
    count = 0
    for A in product(rows, repeat=2):
        if rank(A) < 2:
            continue
        witnesses = [x for x in torus if accepted(A, x)]
        if rank(witnesses) != 2:
            raise ArithmeticError((A, witnesses))
        for b in rows[1:]:
            if not any(pair(b, x) for x in witnesses):
                raise ArithmeticError((A, b))
            count += 1
    if count != 480 * 24:
        raise ArithmeticError(count)
    # No witness exists for this invertible matrix below the field threshold.
    bad = ((1, 1), (1, 2))
    if rank(bad, 3) != 2 or any(accepted(bad, x, 3) for x in product(range(3), repeat=2)):
        raise ArithmeticError("ternary control")
    print("All 480 matrices of order two and", count, "additional forms passed")


def larger():
    rng = Random(221712)
    for n in (12, 15, 17, 22):
        def vector(low=0):
            return tuple(rng.randrange(low, 5) for _ in range(n))

        count = 0
        while count < 8:
            A = tuple(vector() for _ in range(n))
            if rank(A) != n:
                continue
            b = vector()
            if not any(b):
                continue
            basis = []
            for _ in range(100000):
                x = vector(1)
                if accepted(A, x) and pair(b, x) and rank(basis + [x]) > len(basis):
                    basis.append(x)
                    if len(basis) == n:
                        break
            if len(basis) != n or any(not accepted(A + (b,), x) for x in basis):
                raise ArithmeticError((A, b, basis))
            count += 1
        print("Order", n, "verified", count, "witness bases with a further form")


if __name__ == "__main__":
    small()
    larger()
