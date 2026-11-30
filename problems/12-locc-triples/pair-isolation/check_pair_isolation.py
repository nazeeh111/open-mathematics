"""Exclude pair-isolating first effects on the exact quaternionic fixture."""

from fractions import Fraction as Q
from itertools import combinations
from math import floor, isqrt
from pathlib import Path
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "spin-continuation"))

from check_spin_glue import gate_fixture, identity, lift
from check_continuation import PAULIS, inverse, product, trace
from check_joint import Interval, interval
from instance import add, adjoint, conjugate, mul, scale


PAIRS = tuple(combinations(range(3), 2))
SIGNS = ((1, 1), (1, -1), (-1, 1), (-1, -1))
SUBCELLS = ((-1, -1), (-1, 1), (1, -1), (1, 1))
SEED_SCALE = 10**9
ROOT_SCALE = 10**24


def floor_root(value):
    scaled = value * ROOT_SCALE**2
    return isqrt(scaled.numerator // scaled.denominator)


def sqrt_enclosure(value):
    lower = max(value.lo, Q(0))
    return Interval(Q(floor_root(lower), ROOT_SCALE),
                    Q(floor_root(value.hi) + 1, ROOT_SCALE))


def add_diagonal(matrix, value):
    return tuple(tuple(add(entry, value) if i == j else entry
                       for j, entry in enumerate(row))
                 for i, row in enumerate(matrix))


def spectral_basis(relative, columns):
    """Enclose one fixed orthonormal basis ordered by opposite eigenvalues."""
    assert len(columns) == 4 and all(0 <= column < 4 for column in columns)
    second_trace = trace(product(relative, relative))
    assert second_trace[1] == 0
    c_squared = (4 + second_trace[0]) / 8
    assert 0 < c_squared < 1
    c = sqrt_enclosure(interval(c_squared))
    s = sqrt_enclosure(interval(1 - c_squared))
    positive = (c, s)
    conjugate_positive = conjugate(positive)
    eigenvalues = (positive, scale(-1, positive),
                   conjugate_positive, scale(-1, conjugate_positive))
    enclosed_relative = lift(relative)
    rays = []
    for index, column in enumerate(columns):
        polynomial = lift(identity(4))
        for other, eigenvalue in enumerate(eigenvalues):
            if other != index:
                polynomial = product(
                    polynomial, add_diagonal(enclosed_relative, scale(-1, eigenvalue))
                )
        vector = [row[column] for row in polynomial]
        norm_squared = sum(mul(value, conjugate(value))[0] for value in vector)
        reciprocal = inverse(sqrt_enclosure(norm_squared))
        rays.append([scale(reciprocal, value) for value in vector])
    return tuple(zip(*rays))


def phase(sign, t):
    denominator = 1 + t**2
    return (sign * (1 - t**2) / denominator, sign * 2 * t / denominator)


def half_sum(values):
    result = (interval(0), interval(0))
    for value in values:
        result = add(result, value)
    return scale(Q(1, 2), result)


def compress(matrix, phases):
    entries = []
    for i in range(2):
        row = []
        for j in range(2):
            left, right = conjugate(phases[i]), phases[j]
            a, b = matrix[2 * i][2 * j:2 * j + 2]
            c, d = matrix[2 * i + 1][2 * j:2 * j + 2]
            row.append(half_sum((a, mul(b, right), mul(c, left), mul(d, mul(left, right)))))
        entries.append(tuple(row))
    return tuple(entries)


def rows_at_center(relatives, signs, center):
    phases = tuple(tuple(interval(x) for x in phase(sign, t))
                   for sign, t in zip(signs, center))
    values = []
    for relative in relatives:
        compression = compress(relative, phases)
        values.append([trace(product(compression, pauli)) for pauli in PAULIS])
    # Match the seed generator: two real rows, then two imaginary rows.
    return [tuple(value[part] for value in row) for part in range(2) for row in values]


def cover(relatives, signs, node, center=(Q(0), Q(0)), radius=Q(1), depth=0):
    assert isinstance(node, list) and len(node) == 4 and depth <= 8
    if isinstance(node[0], int):
        assert all(type(value) is int for value in node)
        witness = [Q(value, SEED_SCALE) for value in node]
        assert sum(value**2 for value in witness) <= 1
        rows = rows_at_center(relatives, signs, center)
        a, *b = [sum(weight * entry for weight, entry in zip(witness, column))
                 for column in zip(*rows)]
        vector_bound_squared = sum(entry.bound()**2 for entry in b)
        uncertainty = 8 * radius
        margin = a.lo - uncertainty - sqrt_enclosure(interval(vector_bound_squared)).hi
        assert margin > 0
        return 1, margin

    half = radius / 2
    checks = [cover(relatives, signs, child, (center[0] + dx * half, center[1] + dy * half),
                    half, depth + 1)
              for child, (dx, dy) in zip(node, SUBCELLS)]
    return sum(count for count, _ in checks), min(margin for _, margin in checks)


def verify_direction(gates, data, name):
    relatives = [product(adjoint(gates[i]), gates[j]) for i, j in PAIRS]
    assert len(data) == 3
    for index, (edge, record) in enumerate(zip(PAIRS, data)):
        basis = spectral_basis(relatives[index], record["pivots"])
        others = [product(adjoint(basis), product(lift(relative), basis))
                  for j, relative in enumerate(relatives) if j != index]
        charts = record["charts"]
        assert len(charts) == 4
        results = [cover(others, signs, tree) for signs, tree in zip(SIGNS, charts)]
        count = sum(count for count, _ in results)
        margin = min(margin for _, margin in results)
        # Quote an outward-rounded lower bound on the certified separation.
        displayed = floor(margin * 10**8)
        print(f"{name}, labels {edge}: {count} cells, margin at least {displayed / 10**8:.8f}.",
              flush=True)


def main():
    if not __debug__:
        raise RuntimeError("certificate verification requires assertions")
    with gzip.open(HERE / "isotropic_spin_cover.json.gz", "rt", encoding="utf-8") as data_file:
        data = json.load(data_file)
    assert len(data) == 2
    gates = gate_fixture()
    verify_direction(gates, data[0], "Alice first")
    verify_direction(tuple(map(adjoint, gates)), data[1], "Bob first")


if __name__ == "__main__":
    main()
