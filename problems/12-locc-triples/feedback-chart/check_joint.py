"""Certify the coupled Alice effects and Bob frames with rational intervals.

coupled_seed.json stores x in units of 10^-14. Pivots and branch charts/rows
are zero-based. An independently checked preconditioner is generated at runtime.
"""
import json
from decimal import Decimal, localcontext
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from instance import add, adjoint, conjugate, encodings, matrix_product, mul, scale


RADIUS = Q(1, 10**7)
INPUT_RADIUS = Q(1, 10**12)
PAIRS = ((1, 0), (2, 0), (2, 1))
UPPER = tuple(combinations(range(4), 2))
ROUND = 10**14


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __add__(self, other):
        other = interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -interval(other)

    def __mul__(self, other):
        other = interval(other)
        products = (self.lo * other.lo, self.lo * other.hi,
                    self.hi * other.lo, self.hi * other.hi)
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def bound(self):
        return max(abs(self.lo), abs(self.hi))

    def rounded(self):
        numerator = round((self.lo + self.hi) * ROUND / 2)
        return numerator, (self - Q(numerator, ROUND)).bound()


def interval(value, radius=0):
    if isinstance(value, Interval):
        return value
    return Interval(Q(value) - radius, Q(value) + radius)


ZERO = (interval(0), interval(0))
ONE = (interval(1), interval(0))
IDENTITY = tuple(tuple(ONE if i == j else ZERO for j in range(4)) for i in range(4))


def hermitian(values, traceless):
    diagonal = list(values[:3 if traceless else 4])
    if traceless:
        diagonal.append(-sum(diagonal))
    offset = 3 if traceless else 4
    upper = dict(zip(UPPER, zip(values[offset:offset+6], values[offset+6:offset+12])))
    return tuple(tuple((diagonal[i], interval(0)) if i == j else
                       upper[i, j] if i < j else conjugate(upper[j, i])
                       for j in range(4)) for i in range(4))


def coordinates(matrix):
    return ([matrix[i][i][0] for i in range(4)]
            + [matrix[i][j][0] for i, j in UPPER]
            + [matrix[i][j][1] for i, j in UPPER])


def basis(count, traceless):
    return [hermitian([interval(i == j) for i in range(count)], traceless)
            for j in range(count)]


def dot(row, col):
    value = ZERO
    for x, y in zip(row, col):
        value = add(value, mul(x, y))
    return value


def expectation(matrix, y):
    return dot(tuple(map(conjugate, y)), (dot(row, y) for row in matrix))


def trace(matrix):
    return tuple(sum(matrix[i][i][k] for i in range(4)) for k in range(2))


def outer(y, z):
    return tuple(tuple(mul(a, conjugate(b)) for b in z) for a in y)


def product(a, b):
    return matrix_product(a, b, zero=ZERO)


def padded_ray(x, chart):
    free = [i for i in range(4) if i != chart]
    y = [ONE] * 4
    for j, i in enumerate(free):
        y[i] = x[j], x[3+j]
    directions = []
    for k in range(2):
        for i in free:
            dy = [ZERO] * 4
            dy[i] = (ONE[0], ZERO[0]) if k == 0 else (ZERO[0], ONE[0])
            directions.append(dy)
    return y, directions


class Equations:
    def __init__(self, unitaries, data, branch_sizes=(6,7)):
        self.unitaries = unitaries
        self.branches = data["branches"]
        self.pivots = data["pivots"]
        self.size = len(data["x"])
        self.blocks = {}
        start = 15
        assert [branch["sign"] for branch in self.branches] == [1, -1] or [
            branch["sign"] for branch in self.branches] == [-1, 1]
        assert sorted(len(branch["charts"]) for branch in self.branches) == list(branch_sizes)
        for branch in self.branches:
            charts, rows = branch["charts"], branch["rows"]
            assert all(0 <= chart < 4 for chart in charts)
            assert len(rows) == len(set(rows)) == 10 and all(0 <= row < 16 for row in rows)
            self.blocks[branch["sign"]] = list(range(start, start + 7 * len(charts), 7))
            start += 7 * len(charts)
        assert start == self.size
        assert len(set(self.pivots)) == len(self.pivots)
        assert all(0 <= i < self.size for i in self.pivots)
        self.conjugates = [adjoint(u) for u in unitaries]
        self.h_basis = basis(15, True)
        self.derivatives = [self.cross(h) for h in self.h_basis]

    def cross(self, block):
        return [product(product(self.unitaries[i], block), self.conjugates[j])
                for i, j in PAIRS]

    def evaluate(self, x, jacobian=False):
        h = hermitian(x[:15], True)
        crossed_h = self.cross(h)
        values, derivatives = [], []
        zero = interval(0)

        def append(value, derivative):
            values.append(value)
            if jacobian:
                derivatives.append([derivative.get(i, zero) for i in self.pivots])

        for pair, matrix in enumerate(crossed_h):
            for k, part in enumerate(trace(matrix)):
                append(part, {j: trace(ds[pair])[k] for j, ds in enumerate(self.derivatives)})

        for branch in self.branches:
            sign = branch["sign"]
            t = tuple(tuple(add(IDENTITY[i][j], scale(sign, h[i][j])) for j in range(4))
                      for i in range(4))
            crossed = self.cross(t)
            completion = [interval(-int(i < 4)) for i in range(16)]
            completion_derivative = [{} for i in range(16)]
            for chart, start in zip(branch["charts"], self.blocks[sign]):
                y, directions = padded_ray(x[start:start+6], chart)
                weight = x[start+6]
                for pair, matrix in enumerate(crossed):
                    value = expectation(matrix, y)
                    if jacobian:
                        my = [dot(row, y) for row in matrix]
                        ym = [dot(list(map(conjugate, y)), col) for col in zip(*matrix)]
                        grad = [scale(sign, expectation(ds[pair], y)) for ds in self.derivatives]
                        for direction in directions:
                            grad.append(add(dot(list(map(conjugate, direction)), my), dot(ym, direction)))
                        indexes = list(range(15)) + list(range(start, start+6))
                    for k in range(2):
                        append(value[k], dict(zip(indexes, (g[k] for g in grad))) if jacobian else {})
                y_outer = coordinates(outer(y, y))
                for i, entry in enumerate(y_outer):
                    completion[i] += weight * entry
                    if jacobian:
                        completion_derivative[i][start+6] = entry
                if jacobian:
                    for j, dy in enumerate(directions):
                        first, second = coordinates(outer(dy, y)), coordinates(outer(y, dy))
                        for i in range(16):
                            completion_derivative[i][start+j] = weight * (first[i] + second[i])
            for i in branch["rows"]:
                append(completion[i], completion_derivative[i])
        assert len(values) == len(self.pivots)
        return values, derivatives

    def complement(self, x, branch):
        h = hermitian(x[:15], True)
        sign = branch["sign"]
        t = tuple(tuple(add(IDENTITY[i][j], scale(sign, h[i][j])) for j in range(4))
                  for i in range(4))
        cross = self.cross(t)
        rest = sorted(set(range(16)) - set(branch["rows"]))
        # Applying the trace functionals to the Hermitian coordinate basis
        # automatically supplies the factor of two in off-diagonal terms.
        values = [[trace(product(e, c)) for e in self.completion_basis(rest)] for c in cross]
        return [[entry[k] for entry in row] for row in values for k in range(2)]

    @staticmethod
    def completion_basis(indices):
        all_basis = basis(16, False)
        return [all_basis[i] for i in indices]


def invert(matrix, number):
    n = len(matrix)
    rows = [[number(value) for value in row] + [number(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for col in range(n):
        pivot = max(range(col, n), key=lambda i: abs(rows[i][col]))
        assert rows[pivot][col]
        rows[col], rows[pivot] = rows[pivot], rows[col]
        factor = rows[col][col]
        rows[col] = [value / factor for value in rows[col]]
        for i in range(n):
            if i != col:
                factor = rows[i][col]
                if factor:
                    rows[i] = [a - factor * b for a, b in zip(rows[i], rows[col])]
    return [row[n:] for row in rows]


def preconditioner(jacobian, output_scale):
    # Decimal proposes K, but the rational interval checks decide acceptance.
    with localcontext() as context:
        context.prec = 35
        center = [[Decimal(value.rounded()[0]) / ROUND for value in row] for row in jacobian]
        return [[round(value * output_scale) for value in row] for row in invert(center, Decimal)]


def contraction_bound(inverse, inverse_scale, jacobian):
    """Bound ||I-KJ||∞ uniformly over an interval matrix J."""
    boxes = [[value.rounded() for value in row] for row in jacobian]
    middle = [[value for value, _ in row] for row in boxes]
    uncertainty = [sum(error for _, error in row) for row in boxes]
    columns = list(zip(*middle))
    scale_product = inverse_scale * ROUND
    return max(
        Q(sum(abs(scale_product * (i == j) - sum(a*b for a, b in zip(row, col)))
              for j, col in enumerate(columns)), scale_product)
        + sum(Q(abs(a), inverse_scale) * error for a, error in zip(row, uncertainty))
        for i, row in enumerate(inverse)
    )


def displacement_bound(inverse, inverse_scale, residual):
    boxes = [value.rounded() for value in residual]
    return max(Q(abs(sum(a * center for a, (center, _) in zip(row, boxes))),
                 inverse_scale * ROUND)
               + sum(Q(abs(a), inverse_scale) * error for a, (_, error) in zip(row, boxes))
               for row in inverse)


def verify_seed(unitaries, data, radius, branch_sizes=(6,7), scale=10**11):
    eq = Equations(unitaries, data, branch_sizes)
    assert all(type(value) is int for value in data["x"])
    x = [Q(value, 10**14) for value in data["x"]]
    active = set(eq.pivots)
    box = [interval(center, radius if i in active else 0) for i, center in enumerate(x)]
    h = hermitian(box[:15], True)
    norm_squared = sum(re.bound()**2 + im.bound()**2 for row in h for re, im in row)
    assert norm_squared < 1
    assert all(act.lo > 0 for starts in eq.blocks.values() for start in starts
               for act in [box[start+6]])
    residual, _ = eq.evaluate(list(map(interval, x)))
    _, jacobian = eq.evaluate(box, jacobian=True)
    inverse_scale = scale
    inverse = preconditioner(jacobian, inverse_scale)
    contraction = contraction_bound(inverse, inverse_scale, jacobian)
    displacement = displacement_bound(inverse, inverse_scale, residual)
    assert contraction < 1
    assert displacement + contraction * radius < radius

    # A root from Banach's theorem, and invertible K and J from ||I-KJ||<1.
    # On each branch both the weighted projector sum and I lie in the trace
    # kernel. Invertibility of the complementary minor then recovers all
    # six completeness coordinates omitted from the coupled equations.
    for branch in eq.branches:
        minor = eq.complement(box, branch)
        scale_minor = 10**12
        approx_inverse = preconditioner(minor, scale_minor)
        assert contraction_bound(approx_inverse, scale_minor, minor) < 1
    return contraction, displacement


def main():
    if not __debug__:
        raise RuntimeError("certificate verification requires assertions")
    data = json.loads(Path(__file__).with_name("coupled_seed.json").read_text())
    centers, error = encodings()
    unitaries = [tuple(tuple(tuple(interval(value, error + INPUT_RADIUS) for value in entry)
                             for entry in row) for row in matrix) for matrix in centers]
    contraction,displacement = verify_seed(unitaries,data,RADIUS)
    print(f"Verified a joint root. Contraction and displacement bounds approximately "
          f"{float(contraction):.4g} and {float(displacement):.4g}.")
    print("The same checks cover orthogonal unitary inputs within 10^-12 per real entry coordinate.")
    print("Verified positive weights, positive definite Alice effects, and both exact Bob POVMs.")


if __name__ == "__main__":
    main()
