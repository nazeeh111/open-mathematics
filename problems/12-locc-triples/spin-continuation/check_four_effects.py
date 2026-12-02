"""Exact regularity of four rank-two Alice effects on certified spin inputs."""

from fractions import Fraction as Q
from itertools import combinations
from math import floor
from pathlib import Path
import json

PROBLEM = Path(__file__).resolve().parents[1]

from check_spin_glue import (
    FIXTURES,
    certify,
    coordinates,
    gate_fixture,
    get_plane,
    hermitian,
    identity,
    lift,
)
from check_continuation import (
    adjugate,
    determinant_two,
    hull_round,
    inverse,
    product,
    solve,
    trace,
)
from check_joint import interval
from instance import adjoint, scale


PIVOTS = {
    "spin": (
        38,
        28,
        13,
        12,
        39,
        23,
        29,
        45,
        3,
        16,
        11,
        33,
        8,
        22,
        31,
        18,
        37,
        4,
        30,
        10,
        14,
        9,
        21,
        55,
        40,
        46,
        61,
        60,
        50,
        26,
        49,
        27,
        58,
        63,
    ),
    "imprimitive": (
        11,
        25,
        43,
        41,
        27,
        9,
        24,
        42,
        8,
        18,
        35,
        1,
        26,
        12,
        13,
        23,
        40,
        22,
        37,
        46,
        29,
        10,
        7,
        47,
        52,
        21,
        57,
        59,
        30,
        56,
        50,
        58,
        53,
        44,
    ),
}
PERTURBATION = (1, -2, 0, 1, -1)


def matrix_sum(*terms):
    result = []
    for rows in zip(*terms):
        row = []
        for entries in zip(*rows):
            row.append(tuple(sum(entry[k] for entry in entries) for k in range(2)))
        result.append(tuple(row))
    return tuple(result)


def scaled(matrix, scalar):
    return tuple(tuple(scale(scalar, entry) for entry in row) for row in matrix)


def projection(frame, gram):
    numerator = product(product(frame, adjugate(gram)), adjoint(frame))
    result = scaled(numerator, inverse(determinant_two(gram)[0]))
    return tuple(
        tuple(tuple(hull_round(part) for part in entry) for entry in row)
        for row in result
    )


def tangent(projection, direction):
    left = product(projection, direction)
    right = product(direction, projection)
    overlap = product(left, projection)
    return matrix_sum(left, right, scaled(overlap, -1))


def verify(fixture):
    raw_gates = gate_fixture(fixture)
    gates = tuple(map(lift, raw_gates))
    _, seed_name = FIXTURES[fixture]
    seed = json.loads((PROBLEM / "spin-continuation" / seed_name).read_text())
    shift = 10**8 if fixture == "spin" else 10**7
    moved = dict(seed, x=[x + shift * y for x, y in zip(seed["x"], PERTURBATION)])
    eye = lift(identity(4))
    supports = []
    for data in (seed, moved):
        frame, gram = get_plane(raw_gates, data)
        margin = certify(gates, frame, gram, data)
        assert margin > 0
        p = projection(frame, gram)
        supports.extend((p, matrix_sum(eye, scaled(p, -1))))
        displayed = floor(margin * 10**8) / 10**8
        print(
            f"{fixture}: Bob continuation certified on a nearby pair, weight > {displayed:.8f}.",
            flush=True,
        )

    relatives = [
        product(adjoint(gates[i]), gates[j]) for i, j in combinations(range(3), 2)
    ]
    hermitians = [hermitian([interval(i == j) for i in range(16)]) for j in range(16)]
    columns = []
    for index, p in enumerate(supports):
        for direction in hermitians:
            change = tangent(p, direction)
            column = [interval(0)] * 18
            if index < 3:
                overlaps = [
                    part
                    for relative in relatives
                    for part in trace(product(change, relative))
                ]
                column[6 * index : 6 * index + 6] = overlaps
            columns.append(column + list(coordinates(change)))

    pivots = PIVOTS[fixture]
    assert len(pivots) == len(set(pivots)) == 34
    # Outward interval elimination certifies all 34 pivots as nonzero.
    minor = [list(row) for row in zip(*(columns[j] for j in pivots))]
    solve(minor, [Q(0)] * 34)
    print(f"{fixture}: the four-effect differential has exact rank 34.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    verify("spin")
    verify("imprimitive")
