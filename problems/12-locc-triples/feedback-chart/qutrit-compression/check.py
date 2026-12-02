"""Exact support-root and common-metric obstruction on the first real fixture."""

from fractions import Fraction as Q
from itertools import combinations, permutations
from math import floor
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
CHART = HERE.parent
sys.path.insert(0, str(CHART / "pencil"))
sys.path.insert(0, str(CHART))
sys.path.insert(0, str(CHART / "projective-continuation"))
from check_endpoint import hull_round, inverse
from check_continuation import trace
from check_hollow_sections import certify, exact_case, separate
from check_joint import Interval, interval
from instance import add, adjoint, conjugate, mul, scale, matrix_product


ZERO = (interval(0), interval(0))
ONE = (interval(1), interval(0))


def rounded(value):
    return tuple(hull_round(x) for x in value)


def matrix_product_rounded(a, b):
    result = matrix_product(a, b)
    return tuple(tuple(rounded(x) for x in row) for row in result)


def frame(normal_covector, pivot):
    """Columns of a graph basis for the kernel of a covector."""
    columns = [i for i in range(4) if i != pivot]
    return tuple(
        tuple(
            scale(-1, normal_covector[j]) if i == pivot else ONE if i == j else ZERO
            for j in columns
        )
        for i in range(4)
    )


def reciprocal(z):
    a, b = z
    length = a * a + b * b
    assert length.lo > 0
    return rounded(scale(inverse(length), conjugate(z)))


def invert(matrix):
    """Gaussian elimination with outward rounding and guaranteed pivots."""
    size = len(matrix)
    rows = [
        list(row) + [ONE if i == j else ZERO for j in range(size)]
        for i, row in enumerate(matrix)
    ]
    for j in range(size):

        def midpoint_norm(i):
            return sum((x.lo + x.hi) ** 2 for x in rows[i][j])

        pivot = max(range(j, size), key=midpoint_norm)
        rows[j], rows[pivot] = rows[pivot], rows[j]
        divisor = reciprocal(rows[j][j])
        rows[j][j + 1 :] = [rounded(mul(x, divisor)) for x in rows[j][j + 1 :]]
        for i, row in enumerate(rows):
            if i != j:
                factor = row[j]
                rows[i][j + 1 :] = [
                    rounded(add(x, scale(-1, mul(factor, y))))
                    for x, y in zip(row[j + 1 :], rows[j][j + 1 :])
                ]
    return tuple(tuple(row[size:]) for row in rows)


def commutator_traces(gates, pair, charts):
    b, row = pair
    input_frame = frame(row, charts[1][0])
    output_frame = frame(tuple(map(conjugate, b)), charts[0][0])
    compressed = [
        matrix_product_rounded(
            adjoint(output_frame), matrix_product_rounded(gate, input_frame)
        )
        for gate in gates
    ]
    normalizer = invert(compressed[0])
    w, v = [matrix_product_rounded(normalizer, x) for x in compressed[1:]]
    wv, vw = matrix_product_rounded(w, v), matrix_product_rounded(v, w)
    k = matrix_product_rounded(wv, invert(vw))
    ki = matrix_product_rounded(vw, invert(wv))
    return trace(k), trace(ki)


def main():
    if not __debug__:
        raise RuntimeError("certificate verification requires assertions")
    gates = exact_case((-3, 1, -1, -2), (4, 4, -4, 3), Q(51164507, 107033232))
    radius = Q(1, 10**12)
    gates = [
        tuple(
            tuple(
                tuple(Interval(x.lo - radius, x.hi + radius) for x in entry)
                for entry in row
            )
            for row in matrix
        )
        for matrix in gates
    ]
    relatives = [
        matrix_product_rounded(
            matrix_product_rounded(adjoint(gates[i]), gates[j]), adjoint(gates[i])
        )
        for i, j in permutations(range(3), 2)
    ]
    seeds = json.loads((HERE / "supports.json").read_text())
    assert len(seeds) == 20
    roots = [certify(relatives, record, Q(1, 10**8)) for record in seeds]
    for (a, b), (c, d) in combinations(roots, 2):
        assert separate(a, c) or separate(b, d)
    records = [
        commutator_traces(gates, pair, charts) for pair, charts in zip(roots, seeds)
    ]
    weakest = None
    cross_weakest = None
    for i, (_, inverse_trace) in enumerate(records):
        for j, (direct_trace, _) in enumerate(records):
            defect = add(inverse_trace, scale(-1, conjugate(direct_trace)))
            margin = max(max(x.lo, -x.hi) for x in defect)
            assert margin > 0
            cross_weakest = (
                margin if cross_weakest is None else min(cross_weakest, margin)
            )
            if i == j:
                weakest = margin if weakest is None else min(weakest, margin)
    print(
        "Certified 20 distinct regular projective support roots and invertible compressions."
    )
    bound = floor(weakest * 10**5) / 10**5
    print(
        f"Every commutator violates tr(K^-1)=conj(tr K), coordinate defect > {bound:.5f}."
    )
    cross_bound = floor(cross_weakest * 10**5) / 10**5
    print(
        f"All 400 inverse/direct conjugate cross-pairs are disjoint, coordinate defect > {cross_bound:.5f}."
    )
    print(
        "Scope: normalized trace-orthogonal unitary inputs within 1e-12 per real and imaginary coordinate."
    )


if __name__ == "__main__":
    main()
