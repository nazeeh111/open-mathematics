"""Exact rational checks for the projective-first three-message protocol."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import ceil, floor
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from check_joint import Interval, interval
from instance import add, adjoint, conjugate, encodings, matrix_product, mul, scale

PAIRS = tuple(combinations(range(3), 2))
SCALE = 10**16
INPUT_RADIUS = Q(1, 10**15)


@dataclass(frozen=True)
class Jet:
    value: Interval
    derivative: tuple

    def constant(self, value):
        return value if isinstance(value, Jet) else Jet(interval(value), (interval(0),) * len(self.derivative))

    def __add__(self, other):
        other = self.constant(other)
        return Jet(self.value + other.value, tuple(x + y for x, y in zip(self.derivative, other.derivative)))

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.value, tuple(-x for x in self.derivative))

    def __sub__(self, other):
        return self + -self.constant(other)

    def __mul__(self, other):
        other = self.constant(other)
        return Jet(self.value * other.value,
                   tuple(self.value * y + other.value * x for x, y in zip(self.derivative, other.derivative)))

    __rmul__ = __mul__


def lift(x, n=0):
    return Jet(interval(x), (interval(0),) * n) if n else interval(x)


def complex_lift(matrix, n):
    return tuple(tuple(tuple(lift(x, n) for x in z) for z in row) for row in matrix)


def product(a, b):
    return matrix_product(a, b, zero=(0, 0))


def trace(matrix):
    return tuple(sum(row[i][p] for i, row in enumerate(matrix)) for p in range(2))


def adjugate(a):
    return ((a[1][1], scale(-1, a[0][1])), (scale(-1, a[1][0]), a[0][0]))


def determinant_two(a):
    return add(mul(a[0][0], a[1][1]), scale(-1, mul(a[0][1], a[1][0])))


def null_frame(matrix, pivots):
    """Polynomial basis of the kernel of a two-by-four matrix."""
    p, q = pivots
    free = [j for j in range(4) if j not in pivots]
    pivot = tuple((row[p], row[q]) for row in matrix)
    determinant = determinant_two(pivot)
    remain = tuple(tuple(row[j] for j in free) for row in matrix)
    dependent = product(adjugate(pivot), remain)
    rows = [None] * 4
    rows[p], rows[q] = (tuple(scale(-1, z) for z in row) for row in dependent)
    rows[free[0]] = (determinant, (0, 0))
    rows[free[1]] = ((0, 0), determinant)
    return tuple(rows), determinant


def make_forms(gates, frame):
    images = [product(gate, frame) for gate in gates]
    metric = product(adjoint(frame), frame)
    weighted = [product(image, adjugate(metric)) for image in images]
    overlaps = {(i, j): product(weighted[j], adjoint(images[i]))
                for i in range(3) for j in range(3)}
    return images, metric, overlaps


def arithmetic_interval(x):
    if isinstance(x, Jet):
        return x.value
    return interval(x)


def hull_round(value):
    value = arithmetic_interval(value)
    return Interval(Q(floor(value.lo * SCALE), SCALE),
                    Q(ceil(value.hi * SCALE), SCALE))


def midpoint(a):
    return (a.lo + a.hi) / 2


def inverse(x):
    assert not x.lo <= 0 <= x.hi
    return Interval(1 / x.hi, 1 / x.lo)


def solve(matrix, target):
    """Enclose the unique solution, certifying a nonzero pivot at each step."""
    rows = [[hull_round(x) for x in row] + [hull_round(b)] for row, b in zip(matrix, target)]
    size = len(rows)
    for i in range(size):
        chosen = max(range(i, size), key=lambda j: abs(midpoint(rows[j][i])))
        rows[i], rows[chosen] = rows[chosen], rows[i]
        divisor = inverse(rows[i][i])
        rows[i][i + 1:] = [hull_round(value * divisor) for value in rows[i][i + 1:]]
        for j in range(size):
            if i == j:
                continue
            factor = rows[j][i]
            rows[j][i + 1:] = [hull_round(x - factor * y)
                                for x, y in zip(rows[j][i + 1:], rows[i][i + 1:])]
    return tuple(row[-1] for row in rows)


SIGNS = tuple((perm, (-1)**sum(perm[i] > perm[j] for i, j in combinations(range(4), 2)))
              for perm in permutations(range(4)))
PAULIS = (
    (((1, 0), (0, 0)), ((0, 0), (1, 0))),
    (((0, 0), (1, 0)), ((1, 0), (0, 0))),
    (((0, 0), (0, -1)), ((0, 1), (0, 0))),
    (((1, 0), (0, 0)), ((0, 0), (-1, 0))),
)


def determinant_four(matrix):
    return sum(sign * matrix[0][p[0]] * matrix[1][p[1]]
               * matrix[2][p[2]] * matrix[3][p[3]] for p, sign in SIGNS)


def normalized_ray_matrix(images, overlaps, metadata, values):
    excluded = metadata["excluded"]
    j, k = [index for index in range(3) if index != excluded]
    support, pivot = null_frame(adjoint(images[excluded]), metadata["pivots"])
    affine = (((1, 0),), ((values[0], values[1]),))
    vector = product(support, affine)
    projector = product(vector, adjoint(vector))
    overlap = trace(product(projector, overlaps[j, k]))
    return overlap, projector, pivot


def rank_two_matrix(images, metric, overlaps, metadata, values):
    i, j = metadata["pair"]
    k = 3 - i - j
    coordinate = list(metadata["coordinate"])
    coordinate[metadata["active"]] = values[0]
    h = (((1, 0),), ((coordinate[0], coordinate[1]),))
    mh = product(metric, h)
    other = ((scale(-1, conjugate(mh[1][0])),), (conjugate(mh[0][0]),))
    support, pivot = null_frame((adjoint(product(images[i], h))[0],
                                 adjoint(product(images[j], other))[0]), metadata["pivots"])
    compressed = [product(product(adjoint(support), overlaps[a, k]), support) for a in (i, j)]
    columns = [tuple(x for matrix in compressed for x in trace(product(pauli, matrix)))
               for pauli in PAULIS]
    equations = tuple(zip(*columns))
    return (determinant_four(equations),), equations, support, pivot


def certify_root(function, centers, radius):
    n = len(centers)
    box = [interval(c, radius) for c in centers]
    # Intervals enclose all allowed gate and frame values. The contraction
    # argument is uniform in those parameters, including the exact frame.
    jet_box = [Jet(value, tuple(interval(i == j) for j in range(n))) for i, value in enumerate(box)]
    jet_center = [lift(value, n) for value in centers]
    output = function(jet_box)
    jacobian = tuple(row.derivative for row in output)
    residual = tuple(row.value for row in function(jet_center))
    center_jacobian = [[interval(midpoint(x)) for x in row] for row in jacobian]
    columns = [solve(center_jacobian, [int(i == j) for i in range(n)]) for j in range(n)]
    preconditioner = tuple(tuple(midpoint(x) for x in row) for row in zip(*columns))
    errors = []
    for i, row in enumerate(preconditioner):
        errors.append(sum((interval(i == j) - sum(a * jacobian[k][j] for k, a in enumerate(row))).bound()
                          for j in range(n)))
    contraction = max(errors)
    displacement = max(sum(a * b for a, b in zip(row, residual)).bound() for row in preconditioner)
    assert contraction < 1 and displacement + contraction * radius < radius, (float(contraction), float(displacement), float(radius))
    tight = Q(hull_round(interval(displacement / (1 - contraction))).hi)
    return [interval(center, tight) for center in centers]


def nonzero_complex(value):
    return any(not entry.lo <= 0 <= entry.hi for entry in value)


def coordinates(matrix):
    upper = [matrix[i][j] for i, j in combinations(range(4), 2)]
    return tuple(matrix[i][i][0] for i in range(4)) + tuple(x for z in upper for x in z)


def verify_atom(gates, frame, atom):
    mode = atom["mode"]
    assert len(set(atom["pivots"])) == 2 and all(0 <= p < 4 for p in atom["pivots"])
    centers = [Q(x, SCALE) for x in atom["roots"]]
    radius = Q(atom["radius"], SCALE)
    assert radius > 0
    if mode == "rank2":
        assert tuple(atom["pair"]) in PAIRS
        assert len(atom["rows"]) == len(set(atom["rows"])) == 3
        assert all(0 <= row < 4 for row in atom["rows"])
        assert len(centers) == 1 and len(atom["coordinate"]) == 2 and atom["active"] in (0, 1)
        atom = dict(atom, coordinate=[Q(x, SCALE) for x in atom["coordinate"]])
    else:
        assert mode == "rank1" and len(centers) == 2 and atom["excluded"] in range(3)

    def expression(values):
        dim = len(values[0].derivative)
        images, metric, overlaps = make_forms([complex_lift(gate, dim) for gate in gates],
                                             complex_lift(frame, dim))
        if mode == "rank1":
            return normalized_ray_matrix(images, overlaps, atom, values)[0]
        return rank_two_matrix(images, metric, overlaps, atom, values)[0]

    box = certify_root(expression, centers, radius)
    images, metric, overlaps = make_forms(gates, frame)
    if mode == "rank1":
        _, projector, pivot = normalized_ray_matrix(images, overlaps, atom, box)
        assert nonzero_complex(pivot)
        normalization = inverse(trace(projector)[0])
        effect = tuple(tuple(tuple(hull_round(normalization * x) for x in value)
                             for value in row) for row in projector)
        assert all(trace(product(effect, overlaps[i, i]))[0].lo > 0
                   for i in range(3) if i != atom["excluded"])
        return effect

    _, equations, support, pivot = rank_two_matrix(images, metric, overlaps, atom, box)
    assert nonzero_complex(pivot)
    compression = product(adjoint(support), support)
    trace_row = [trace(product(pauli, compression))[0] for pauli in PAULIS]
    coeff = solve([equations[i] for i in atom["rows"]] + [trace_row], [0, 0, 0, 1])
    # Three independent rows and the zero determinant also enforce the
    # fourth overlap equation. The selected pair already overlaps to zero
    # because its two killed Alice directions are metric-orthogonal.
    h0, h1, h2, h3 = coeff
    assert h0.lo > 0 and h0.lo**2 > h1.bound()**2 + h2.bound()**2 + h3.bound()**2
    h = (((h0+h3, interval(0)), (h1, -h2)), ((h1, h2), (h0-h3, interval(0))))
    effect = tuple(tuple(tuple(hull_round(x) for x in value) for value in row)
                   for row in product(product(support, h), adjoint(support)))
    assert all(trace(product(effect, overlaps[i, i]))[0].lo > 0 for i in range(3))
    return effect


def certified_weights(matrix, target):
    size = len(target)
    center_matrix = [[interval(midpoint(x)) for x in row] for row in matrix]
    center = [midpoint(x) for x in solve(center_matrix, target)]
    columns = [solve(center_matrix, [int(i == j) for i in range(size)])
               for j in range(size)]
    tester = [[midpoint(x) for x in row] for row in zip(*columns)]
    contraction = max(sum((interval(i == j) - sum(a * matrix[k][j]
                           for k, a in enumerate(row))).bound() for j in range(size))
                      for i, row in enumerate(tester))
    residual = [interval(b) - sum(a * x for a, x in zip(row, center))
                for b, row in zip(target, matrix)]
    displacement = max(sum(a * x for a, x in zip(row, residual)).bound()
                       for row in tester)
    assert contraction < 1, float(contraction)
    radius = displacement / (1 - contraction)
    assert min(center) > radius, (float(min(center)), float(radius))
    return min(center) - radius


def verify_completeness(gates, frame, atoms, rows):
    _, _, overlaps = make_forms(gates, frame)
    # Verify rank six of the orthogonality constraints so their kernel is
    # ten-dimensional. Together with the invertible completeness minor this
    # guarantees the omitted coordinates of the identity equation as well.
    from check_joint import basis
    columns = [tuple(x for i, j in PAIRS for x in trace(product(h, overlaps[i, j])))
               for h in basis(16, traceless=False)]
    gram = [[sum(a[i] * a[j] for a in columns) for j in range(6)] for i in range(6)]
    solve(gram, [0] * 6)
    matrices = []
    for index, atom in enumerate(atoms):
        try:
            matrices.append(coordinates(verify_atom(gates, frame, atom)))
        except AssertionError as error:
            raise ArithmeticError(f"Atom {index}: {error}") from error
    matrix = list(zip(*matrices))
    assert len(rows) == len(set(rows)) == 10 and len(matrices) == 10
    assert all(0 <= row < 16 for row in rows)
    return certified_weights([matrix[i] for i in rows], [Q(i < 4, 4) for i in rows])


def main():
    if not __debug__:
        raise RuntimeError("certificate verification requires assertions")
    from check_projection import certified_frames
    data = json.loads(Path(__file__).with_name("continuation_seed.json").read_text())
    assert len(data) == 2
    centers, error = encodings()
    radius = error + INPUT_RADIUS
    gates = tuple(tuple(tuple(tuple(hull_round(interval(c, radius)) for c in value) for value in row)
                        for row in gate) for gate in centers)
    frames, _, _, _ = certified_frames(gates)
    for index, (frame, branch) in enumerate(zip(frames, data)):
        minimum = verify_completeness(gates, frame, branch["atoms"], branch["rows"])
        print(f"Branch {index}: ten effects certified, minimum weight > {float(minimum):.6g}.", flush=True)
    print("Scope: normalized trace-orthogonal unitary triples within 1e-15 "
          "of the exact fixture per real and imaginary coordinate.")


if __name__ == "__main__":
    main()
