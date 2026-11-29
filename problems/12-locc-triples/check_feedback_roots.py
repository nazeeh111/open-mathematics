"""Exact rational bounds for the feedback root and POVM certificate."""
import json
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path


ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))
UPPER = tuple(combinations(range(4), 2))
RADIUS = Q(1, 10**8)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def scale(s, a):
    return s * a[0], s * a[1]


def conjugate(a):
    return a[0], -a[1]


def mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def adjoint(a):
    return [[conjugate(x) for x in col] for col in zip(*a)]


def complex_dot(a, b):
    return sum_complex(mul(x, y) for x, y in zip(a, b))


def sum_complex(pairs):
    values = list(pairs)
    return sum(x for x, _ in values), sum(y for _, y in values)


def matmul(a, b):
    return [[complex_dot(row, col) for col in zip(*b)] for row in a]


def hermitian_coordinates(a):
    return ([a[i][i][0] for i in range(4)] + [a[i][j][0] for i, j in UPPER]
            + [a[i][j][1] for i, j in UPPER])


def operators(c_raw):
    c = [[(Q(re, 1000), Q(im, 1000)) for re, im in row] for row in c_raw]
    c_star = adjoint(c)
    gram = matmul(c_star, c)
    d0, d1 = (1 - gram[i][i][0] for i in range(2))
    assert d0 > 0 and d0 * d1 > sum(x*x for x in gram[0][1])
    # The Schur complement I - C* C is positive definite.
    id2 = [[ONE, ZERO], [ZERO, ONE]]
    effect = [id2[i] + c[i] for i in range(2)] + [c_star[i] + id2[i] for i in range(2)]

    z = (Q(3, 5), Q(4, 5))
    z2 = mul(z, z)
    identity = [[ONE if i == j else ZERO for j in range(4)] for i in range(4)]
    diagonal = [[ZERO] * 4 for _ in range(4)]
    swap = [[ZERO] * 4 for _ in range(4)]
    for t in range(2):
        for p in range(2):
            row = 2*t + p
            diagonal[row][row] = scale((-1)**p, (z, conjugate(z))[t])
            swap[row][2*t + (1-p)] = (z2, conjugate(z2))[t]
    unitaries = (identity, diagonal, swap)
    assert all(matmul(u, adjoint(u)) == identity for u in unitaries)

    # Conjugation by the tag sign sends E to 2I-E and commutes with U_j.
    tag_sign = [[scale((-1)**(i // 2), identity[i][j]) for j in range(4)]
                for i in range(4)]
    complement = matmul(matmul(tag_sign, effect), tag_sign)
    assert all(matmul(tag_sign, u) == matmul(u, tag_sign) for u in unitaries)
    assert all(add(effect[i][j], complement[i][j]) == scale(2, identity[i][j])
               for i in range(4) for j in range(4))

    hermitians = []
    for i, j in combinations(unitaries, 2):
        a = matmul(matmul(i, effect), adjoint(j))
        a_star = adjoint(a)
        for sign, factor in ((1, (Q(1, 2), Q(0))), (-1, (Q(0), -Q(1, 2)))):
            b = [[mul(factor, add(a[r][s], scale(sign, a_star[r][s])))
                  for s in range(4)] for r in range(4)]
            assert b == adjoint(b)
            assert sum(b[i][i][0] for i in range(4)) == 0
            hermitians.append(b)
    return hermitians


def reduce_rows(matrix, pivot_columns):
    rows = [list(row) for row in matrix]
    rank = 0
    for col in range(pivot_columns):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale_by = rows[rank][col]
        rows[rank] = [v / scale_by for v in rows[rank]]
        for i, row in enumerate(rows):
            factor = row[col]
            if i != rank and factor:
                rows[i] = [a - factor*b for a, b in zip(row, rows[rank])]
        rank += 1
        if rank == len(rows):
            break
    return rank, rows


def inverse(matrix):
    n = len(matrix)
    aug = [list(row) + [Q(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    rank, rows = reduce_rows(aug, n)
    assert rank == n
    return [row[n:] for row in rows]


def vector_norm(v):
    return max(map(abs, v))


def matrix_norm(a):
    return max(sum(map(abs, row)) for row in a)


def apply(a, b):
    return [sum(x*y for x, y in zip(row, b)) for row in a]


def certify_root(chart, raw, hermitians):
    y = [(Q(re, 10**12), Q(im, 10**12)) for re, im in raw]
    assert y[chart] == ONE
    assert all(abs(x) <= 1 for pair in y for x in pair)
    variables = [i for i in range(4) if i != chart]
    f, jacobian = [], []
    for h in hermitians:
        hy = [complex_dot(row, y) for row in h]
        value = complex_dot(list(map(conjugate, y)), hy)
        assert value[1] == 0
        f.append(value[0])
        jacobian.append([2 * hy[i][c] for c in range(2) for i in variables])

    preconditioner = inverse(jacobian)
    # Row sums of |dJ| are bounded by this Hessian bound times the chart radius.
    # Each complex H entry contributes |Re| + |Im| to each real component.
    hessian_bound = max(4 * sum(abs(re) + abs(im)
                                 for i in variables for j in variables
                                 for re, im in [h[i][j]])
                        for h in hermitians)
    contraction = matrix_norm(preconditioner) * hessian_bound * RADIUS
    displacement = vector_norm(apply(preconditioner, f))
    assert contraction < 1 and displacement + contraction * RADIUS < RADIUS
    # Uniform slack for the explicit nearby-input bound in feedback-interior.md.
    assert matrix_norm(preconditioner) < 7
    assert contraction < Q(1, 100000)
    assert displacement < Q(1, 10**10)
    delta = Q(1, 10**12)
    perturbed_q = contraction + 7 * 3600 * delta
    assert perturbed_q < 1
    assert displacement + 7 * 900 * delta + perturbed_q * RADIUS < RADIUS
    # Banach's theorem applied to y - J(seed)^(-1) F(y) gives the true ray.
    # The same contraction bound proves that J at the root is invertible.
    return hermitian_coordinates([[mul(a, conjugate(b)) for b in y] for a in y])


def main():
    data = json.loads(Path(__file__).with_name("feedback_roots.json").read_text())
    hermitians = operators(data["c"])
    rank, _ = reduce_rows([hermitian_coordinates(h) for h in hermitians], 16)
    assert rank == 6
    # Hence the kernel of the six trace equations is ten-dimensional and
    # contains I. The true root projectors belong to that same kernel.
    assert len(data["roots"]) == 10
    centers = [certify_root(chart, raw, hermitians) for chart, raw in data["roots"]]
    rows = data["rows"]
    assert len(set(rows)) == 10 and all(0 <= i < 16 for i in rows)
    center_matrix = [[center[i] for center in centers] for i in rows]
    central_inverse = inverse(center_matrix)
    central_weights = apply(central_inverse, [Q(i < 4) for i in rows])

    # Real or imaginary part of y_i conj(y_j) is a sum/difference of two
    # products. With all real seed coordinates bounded by 1, each entry
    # moves by at most 4r + 2r², also for the diagonal.
    entry_error = 4 * RADIUS + 2 * RADIUS**2
    matrix_error = 10 * entry_error
    q = matrix_norm(central_inverse) * matrix_error
    assert q < 1
    weight_error = q * vector_norm(central_weights) / (1 - q)
    assert min(central_weights) - weight_error > Q(3, 100)
    # Invertible on the ten chosen rows, so distinct true root projectors
    # form a basis of the kernel. Equality on those rows forces equality
    # with I on all sixteen Hermitian coordinates.
    print("Verified ten simple rays and complete positive Bob POVMs for both Alice effects.")
    print("Every unnormalized-projector weight is greater than 3/100.")


if __name__ == "__main__":
    main()
