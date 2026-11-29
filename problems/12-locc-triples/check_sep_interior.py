"""Check the fixed separable interior certificate using Python's standard library."""
import json
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path


ZERO = (0, 0)
PRIME = 1_000_003
PAULIS = (
    ((0, 1), (1, 1)),
    ((1, 1), (0, 1)),
    ((0, 1), (1, -1)),
    ((1, 1), (0, -1)),
)
PHASES = ((1, 0), (0, 1), (-1, 0), (0, -1))
UPPER = tuple(combinations(range(16), 2))


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def conjugate(a):
    return a[0], -a[1]


def scale(n, a):
    return n * a[0], n * a[1]


def mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def norm_squared(a):
    return a[0] ** 2 + a[1] ** 2


def inner(a, b):
    products = [mul(conjugate(x), y) for x, y in zip(a, b)]
    return sum(x for x, _ in products), sum(y for _, y in products)


def act(pauli, phase, vector):
    return tuple(scale(sign, mul(phase[tag], vector[2 * a + tag]))
                 for a, sign in pauli for tag in range(2))


def images(x):
    """Apply 25 times each of the three unitaries."""
    beta = (3, 4)
    beta_sq = mul(beta, beta)
    return (
        tuple(scale(25, a) for a in x),
        tuple(scale(5, a) for a in act(PAULIS[2], (beta, conjugate(beta)), x)),
        act(PAULIS[1], (beta_sq, conjugate(beta_sq)), x),
    )


def gram_det(a, b):
    return inner(a, a)[0] * inner(b, b)[0] - norm_squared(inner(a, b))


def build_seed(record):
    label, x, aux = record
    x = tuple(map(tuple, x))
    ux = images(x)
    a, b = [value for index, value in enumerate(ux) if index != label]
    z = tuple(add(left, scale(5, right)) for left, right in zip(ux[label], aux))
    g, f, c = inner(a, a)[0], inner(b, b)[0], inner(a, b)
    det = gram_det(a, b)
    assert det > 0
    az, bz = inner(a, z), inner(b, z)
    ca = add(scale(f, az), scale(-1, mul(c, bz)))
    cb = add(scale(g, bz), scale(-1, mul(conjugate(c), az)))
    # The positive factor det clears the projection denominator.
    y = tuple(add(scale(det, zi), scale(-1, add(mul(ai, ca), mul(bi, cb))))
              for zi, ai, bi in zip(z, a, b))
    return label, x, y


def vector_product(x, y):
    return tuple(mul(conjugate(a), b) for a in x for b in y)


def hermitian_coords(v):
    upper = tuple(mul(v[i], conjugate(v[j])) for i, j in UPPER)
    return (tuple(map(norm_squared, v)) + tuple(a for a, _ in upper)
            + tuple(b for _, b in upper))


def twirled_coords(v, norm):
    """Coordinates in the payload Bell frame; only equal phase sectors remain."""
    values = []
    for pauli in PAULIS:
        tags = tuple(add(*(scale(sign, v[(2 * a + t) * 4 + 2 * b + s])
                           for a, (b, sign) in enumerate(pauli)))
                     for t in range(2) for s in range(2))
        left, right = tags[0], tags[3]
        re, im = mul(left, conjugate(right))
        values.extend((norm_squared(left), norm_squared(right), re, im,
                       norm_squared(tags[1]), norm_squared(tags[2])))
    return tuple(Q(value, 2 * norm) for value in values)


def orbit(seed):
    label, x, y = seed
    v = vector_product(x, y)
    norm = sum(map(norm_squared, v))
    assert norm > 0
    columns = []
    for pauli in PAULIS:
        for phase in PHASES:
            gx = act(pauli, ((1, 0), phase), x)
            gy = act(pauli, ((1, 0), phase), y)
            transforms = images(gx)
            excluded = [other for index, other in enumerate(transforms) if index != label]
            assert gram_det(*excluded) > 0
            overlaps = [inner(other, gy) for other in transforms]
            assert [overlap != ZERO for overlap in overlaps] == [
                index == label for index in range(3)
            ]
            gv = vector_product(gx, gy)
            assert sum(map(norm_squared, gv)) == norm
            columns.append(hermitian_coords(gv))
    return twirled_coords(v, norm), columns, norm


def solve(columns, rhs):
    rows = [list(row) + [entry] for row, entry in zip(zip(*columns), rhs)]
    size = len(columns)
    assert len(rows) == size
    for k in range(size):
        pivot = next(i for i in range(k, size) if rows[i][k])
        rows[k], rows[pivot] = rows[pivot], rows[k]
        divisor = rows[k][k]
        rows[k] = [value / divisor for value in rows[k]]
        for i, row in enumerate(rows):
            if i != k and row[k]:
                rows[i] = [value - row[k] * other for value, other in zip(row, rows[k])]
    return [row[-1] for row in rows]


def rank_witness(columns, target):
    """Return the number of independent integer columns found modulo PRIME."""
    assert all(PRIME % d for d in range(2, isqrt(PRIME) + 1))
    pivots = {}
    for col in columns:
        v = [x % PRIME for x in col]
        for index in range(len(v)):
            if not v[index]:
                continue
            if index not in pivots:
                inverse = pow(v[index], -1, PRIME)
                pivots[index] = [value * inverse % PRIME for value in v]
                if len(pivots) == target:
                    return target
                break
            base = pivots[index]
            factor = v[index]
            v[index:] = [(a - factor * b) % PRIME
                         for a, b in zip(v[index:], base[index:])]
    return len(pivots)


def main():
    data = json.loads(Path(__file__).with_name("sep_atoms.json").read_text())
    assert len(data["fixed"]) == 36 and len(data["active"]) == 24
    records = data["fixed"] + data["active"]
    assert all(record[0] in range(3) for record in records)
    orbits = [orbit(build_seed(record)) for record in records]
    columns = [coordinates for coordinates, _, _ in orbits]
    target = tuple(Q(value, 16) for value in (1, 1, 0, 0, 1, 1) * 4)
    fixed = Q(1, 100_000)
    rhs = [entry - fixed * sum(col[i] for col in columns[:36])
           for i, entry in enumerate(target)]
    weights = [fixed] * 36 + solve(columns[36:], rhs)
    assert all(weight > 0 for weight in weights) and sum(weights) == 1
    assert tuple(sum(weight * col[i] for weight, col in zip(weights, columns))
                 for i in range(24)) == target

    # Check completeness again in the full computational basis.
    complete = [Q(0)] * 256
    for weight, (_, atom_columns, norm) in zip(weights, orbits):
        for i, values in enumerate(zip(*atom_columns)):
            complete[i] += weight * Q(sum(values), 16 * norm)
    assert complete == [Q(1, 16)] * 16 + [0] * 240

    # Unnormalized integer columns have the same real span as the atoms.
    # All atom cross entries between distinct state labels vanish, imposing
    # six independent real constraints on the 256 Hermitian coordinates.
    count = rank_witness((col for _, cols, _ in orbits for col in cols), 250)
    assert count == 250, count
    print("Verified 60 positive orbit weights and 960 exact regular atoms.")
    print(f"Completeness holds in all 256 coordinates. Rank witness: {count} modulo {PRIME}.")


if __name__ == "__main__":
    main()
