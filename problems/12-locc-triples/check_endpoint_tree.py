"""Replay the endpoint example as a complete Kraus tree over Q(i).

Quadratic phases of each input can be removed before the calculation. Every
matrix below is four by four, including the instruments on the occupied qubit.
The first two nonzero Kraus matrices are followed by two zero padding slots.
"""

import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "feedback-chart"))
from instance import ZERO, add, adjoint, matrix_product, mul, norm_squared, scale


def matrix(rows):
    return tuple(
        tuple((Q(x), Q(0)) if not isinstance(x, tuple) else x for x in row)
        for row in rows
    )


def product_of(*args):
    value = args[0]
    for arg in args[1:]:
        value = matrix_product(value, arg)
    return value


def plus(x, y):
    return tuple(tuple(add(a, b) for a, b in zip(r, s)) for r, s in zip(x, y))


def times(c, x):
    return tuple(tuple(mul(c, v) for v in row) for row in x)


def real_times(c, x):
    return tuple(tuple(scale(c, v) for v in row) for row in x)


def trans(x):
    return tuple(zip(*x))


def mass(x):
    return sum(norm_squared(v) for row in x for v in row)


def diagonal(a, b, c, d):
    return matrix(((a, 0, 0, 0), (0, b, 0, 0), (0, 0, c, 0), (0, 0, 0, d)))


EYE = diagonal(1, 1, 1, 1)
NULL = diagonal(0, 0, 0, 0)
HALF_PHASE = Q(1, 2), Q(1, 2)
ETA_BAR = Q(3, 5), Q(-4, 5)
GATES = (
    EYE,
    diagonal(1, -1, (0, 1), (0, -1)),
    matrix(
        ((0, 1, 0, 0), (-1, 0, 0, 0), (0, 0, 0, scale(-1, ETA_BAR)), (0, 0, ETA_BAR, 0))
    ),
)


def complete(outcomes):
    result = NULL
    for k in outcomes:
        assert len(k) == 4 and all(len(row) == 4 for row in k)
        result = plus(result, product_of(adjoint(k), k))
    assert result == EYE
    return outcomes


def first():
    return complete(
        tuple(
            times(
                HALF_PHASE,
                matrix(((1, 0, 0, -s), (0, 1, s, 0), (0, 0, 0, 0), (0, 0, 0, 0))),
            )
            for s in (1, -1)
        )
        + (NULL, NULL)
    )


def filter_pair(a):
    sign = 1 if a == 0 else -1
    reorder = matrix(((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, -sign), (0, 0, sign, 0)))
    minus = real_times(
        Q(1, 2), matrix(((1, 0, -1, 0), (0, 1, 0, -1), (-1, 0, 1, 0), (0, -1, 0, 1)))
    )
    low = times(HALF_PHASE, minus)
    high = plus(plus(EYE, real_times(-1, minus)), low)
    return complete(tuple(product_of(k, reorder) for k in (low, high)))


def qubit(b):
    if b == 0:
        return complete((diagonal(1, 0, 1, 0), diagonal(0, 1, 0, 1)))
    return complete(
        tuple(
            real_times(
                Q(1, 2),
                matrix(((1, s, 0, 0), (s, 1, 0, 0), (0, 0, 1, s), (0, 0, s, 1))),
            )
            for s in (1, -1)
        )
    )


def readout(xs):
    for i, j in product(range(3), repeat=2):
        if i != j:
            assert product_of(adjoint(xs[i]), xs[j]) == NULL

    def support(x):
        n = mass(x)
        return NULL if n == 0 else real_times(1 / n, product_of(x, adjoint(x)))

    p, q = support(xs[1]), support(xs[2])
    return complete((plus(EYE, real_times(-1, plus(p, q))), p, q))


def replay():
    for u in GATES:
        complete((u,))
    for i, j in product(range(3), repeat=2):
        gram = product_of(adjoint(GATES[i]), GATES[j])
        assert tuple(sum(gram[k][k][part] for k in range(4)) for part in (0, 1)) == (
            (4, 0) if i == j else ZERO
        )
    weights = [[Q(0) for _ in GATES] for _ in GATES]
    count = 0
    for a, first_k in enumerate(first()):
        for b, bob in enumerate(filter_pair(a)):
            for alice in qubit(b):
                xs = [
                    real_times(
                        Q(1, 2), product_of(bob, u, trans(product_of(alice, first_k)))
                    )
                    for u in GATES
                ]
                if any(map(mass, xs)):
                    count += 1
                for j, last in enumerate(readout(xs)):
                    for i, x in enumerate(xs):
                        out = product_of(last, x)
                        assert i == j or out == NULL
                        weights[i][j] += mass(out)
    assert count == 8
    assert weights == [[int(i == j) for j in range(3)] for i in range(3)]
    print("Verified the complete 4 x 2 x 2 x 3 Kraus tree over Q(i).")
    print("Eight nonzero message histories. The probability matrix is exactly I_3.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    replay()
