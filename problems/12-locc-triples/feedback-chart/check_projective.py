"""Exact interval exclusion of projective-first feedback, both directions."""

from fractions import Fraction as Q
from itertools import combinations
from math import ceil, floor

from check_joint import Interval, ZERO, basis, interval
from instance import adjoint, encodings, matrix_product


PAIRS = tuple(combinations(range(3), 2))
PENALTY = 10
INPUT_RADIUS = Q(1, 10**12)
MAX_SUBDIVISION_DEPTH = 2
ROUNDING_SCALE = 10**18


def multiply(left, right):
    return matrix_product(left, right, zero=ZERO)


def trace(matrix):
    return tuple(sum(matrix[i][i][part] for i in range(4)) for part in range(2))


def real_coordinates(matrix):
    """Frobenius coordinates, with all entries retained as real/imaginary pairs."""
    return tuple(part for row in matrix for entry in row for part in entry)


def dot(left, right):
    return sum(x * y for x, y in zip(left, right))


def hull_round(value):
    """Round endpoints outwards to keep Schur-complement denominators bounded."""
    lower = floor(value.lo * ROUNDING_SCALE)
    upper = ceil(value.hi * ROUNDING_SCALE)
    return Interval(Q(lower, ROUNDING_SCALE), Q(upper, ROUNDING_SCALE))


def positive_definite(matrix):
    """Certify positive definiteness by interval elimination without pivoting."""
    schur = [[hull_round(entry) for entry in row] for row in matrix]
    for i in range(len(schur)):
        pivot = schur[i][i]
        if pivot.lo <= 0:
            return False
        reciprocal = hull_round(Interval(1 / pivot.hi, 1 / pivot.lo))
        for j in range(i + 1, len(schur)):
            factor = hull_round(schur[j][i] * reciprocal)
            for k in range(j, len(schur)):
                value = hull_round(schur[j][k] - factor * schur[i][k])
                schur[j][k] = schur[k][j] = value
    return True


def mean(*matrices):
    """An entrywise mean, retaining outward interval bounds."""
    weight = Q(1, len(matrices))
    return tuple(tuple(hull_round(weight * sum(entries)) for entries in zip(*rows))
                 for rows in zip(*matrices))


def compressed_constraint_columns(gates, hermitians):
    relatives = [multiply(adjoint(gates[i]), gates[j]) for i, j in PAIRS]
    return tuple(tuple(part for relative in relatives
                       for part in trace(multiply(relative, h)))
                 for h in hermitians)


def simplex_cover(penalty, corners, depth=0):
    """Certify injectivity of each pencil on the entire weight triangle."""
    center = mean(*corners)
    # If C h=0, the penalty vanishes. A positive-definite test on the
    # ambient coordinate space implies L(vertex) is injective on ker C.
    for vertex in corners:
        form = [
            [penalty[i][j] + (dot(center[i], vertex[j])
                              + dot(center[j], vertex[i])) * Q(1, 2)
             for j in range(len(center))]
            for i in range(len(center))
        ]
        if not positive_definite(form):
            break
    else:
        return 1

    if depth >= MAX_SUBDIVISION_DEPTH:
        raise ArithmeticError("A weight cell could not be certified.")
    a, b, c = corners
    ab, ac, bc = mean(a, b), mean(a, c), mean(b, c)
    children = ((a, ab, ac), (ab, b, bc), (ac, bc, c), (ab, ac, bc))
    return sum(simplex_cover(penalty, child, depth + 1) for child in children)


def exclude_matching_magnitudes(gates):
    hermitians = basis(15, traceless=True)
    constraints = compressed_constraint_columns(gates, hermitians)
    penalty = [[hull_round(PENALTY * dot(a, b)) for b in constraints]
               for a in constraints]
    adjoint_actions = [
        tuple(real_coordinates(multiply(multiply(gate, h), adjoint(gate)))
              for h in hermitians)
        for gate in gates
    ]
    # In a vanishing convex combination of three equal-length vectors,
    # each coefficient is at most 1/2. The three edge midpoints are
    # precisely the vertices of that allowed weight region.
    corners = tuple(mean(adjoint_actions[i], adjoint_actions[j]) for i, j in PAIRS)
    return simplex_cover(penalty, corners)


def exclude_two_mismatches(gates):
    hermitians = basis(16, traceless=False)
    for vertex, gate in enumerate(gates):
        relatives = [multiply(adjoint(gate), other)
                     for index, other in enumerate(gates) if index != vertex]
        columns = []
        for hermitian in hermitians:
            column = []
            for relative in relatives:
                left = real_coordinates(multiply(relative, hermitian))
                right = real_coordinates(multiply(hermitian, relative))
                column.extend(x + y for x, y in zip(left, right))
            columns.append(column)
        if not positive_definite([[dot(a, b) for b in columns] for a in columns]):
            raise ArithmeticError(f"The anticommutator test failed at vertex {vertex}.")


def main():
    centers, error = encodings()
    radius = error + INPUT_RADIUS
    gates = tuple(tuple(tuple(tuple(interval(part, radius) for part in entry)
                              for entry in row) for row in matrix) for matrix in centers)
    transposed = tuple(tuple(zip(*gate)) for gate in gates)
    for side, encoding in (("Alice first", gates), ("Bob first", transposed)):
        cells = exclude_matching_magnitudes(encoding)
        exclude_two_mismatches(encoding)
        print(f"{side}: {cells} weight cells and all three anticommutator tests verified.")
    print("Scope: normalized trace-orthogonal unitary triples within 1e-12 "
          "of the exact fixture per real and imaginary coordinate.")


if __name__ == "__main__":
    main()
