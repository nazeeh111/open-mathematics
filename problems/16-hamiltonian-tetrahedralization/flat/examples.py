"""Independent mesh and path-pair replay on integer realizations."""

import argparse
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, pairwise, permutations
from pathlib import Path

from check import census
from criterion import ROOT, classify
from four import pairings, stacked
from geometry import det, facets, outer, sign
from windows import boundary, check_route, switches, windows, words

from obstruction import augmented, cycle, fillings

sys.path.insert(0, str(ROOT / "covers"))
from verify import compatible

HERE = Path(__file__).resolve().parent


def nine(s):
    return (
        [(0, 0, 2 * s), (0, 0, -2 * s)]
        + [
            (x * s, y * s, 0)
            for x, y in [(20, -8), (26, -4), (28, 0), (26, 4), (20, 8)]
        ]
        + [(27 * s - 1, -2 * s, z) for z in (2, -2)]
    )


def eight():
    return [
        (0, 0, 60),
        (0, 0, -60),
        (600, -180, 0),
        (720, -60, 0),
        (720, 60, 0),
        (600, 180, 0),
        (659, -120, 2),
        (659, 120, 2),
    ]


def signs(P):
    return {c: sign(det(P, *c)) for c in combinations(range(len(P)), 4)}


def replay(P, w, expected, write):
    c = signs(P)
    assert set(w.wall) == facets(P)
    assert outer(w.cells, c) == w.wall or all(
        outer(w.cells, c)[f] == -d for f, d in w.wall.items()
    )
    assert classify(P, w.cells, w.marks)[0] == "planar rim"
    normalized = {t: (d * c[0, 1, 2, 3],) for t, d in c.items()}
    assert all(normalized[t][0] in v for t, v in w.exception.items())
    vol = sum(abs(det(P, 0, *f)) for f in w.wall)
    separated = set()
    all_meshes = set()
    cycles = 0
    example = words(
        {
            "T": "0125 0256 2356 0356 0357 0347 3457 1345 1235",
            "W": "0126 0256 0235 0357 0457 3457 3458 1458 1358 1235 1256",
        }[w.label]
    )
    assert len(set(example)) == len(example)
    assert all(len(set(x) & set(y)) == 3 for x, y in pairwise(example + example[:1]))

    def geometry(row):
        nonlocal cycles
        assert boundary(row) == w.wall
        mesh = tuple(t for t, _ in row)
        all_meshes.add(frozenset(mesh))
        cycles += int(cycle(augmented(mesh, [])))
        assert sum(abs(det(P, *t)) for t, _ in row) == vol
        for (s, _), (t, _) in combinations(row, 2):
            key = frozenset((s, t))
            if key not in separated:
                assert compatible(s, t, P)
                separated.add(key)

    hist, _ = census(w, normalized, geometry)
    assert sum(hist.values()) == expected
    assert frozenset(example) in all_meshes
    assert cycles == {"T": 44, "W": 84}[w.label]
    # Second enumeration with no auxiliary vertices in the path-pair search.
    found = set()
    for mesh in fillings(c, outer(w.cells, c)):
        found.add(frozenset(mesh))
        for _, pairs in pairings(mesh, set(w.marks)):
            assert all(
                set(f) <= set(w.marks[:2]) or set(f) <= set(w.marks[2:]) for f in pairs
            )
    assert found == all_meshes
    print(w.label, cycles, "fillings with a Hamiltonian dual cycle")
    out = HERE / (w.label + ".json")
    record = {
        "vertices": P,
        "cells": w.cells,
        "marks": w.marks,
        "fillings_by_size": dict(sorted(hist.items())),
        "volume6": vol,
        "cyclic_fillings": cycles,
        "hamiltonian_cycle": example,
    }
    text = json.dumps(record) + "\n"
    if write:
        out.write_text(text, encoding="ascii")
    assert out.read_text(encoding="ascii") == text
    print(
        w.label,
        expected,
        "fillings, 0 switches, volume6",
        vol,
        "histogram",
        sorted(hist.items()),
    )


def compare(P, cells):
    """All mark sets by direct dual path search on every signed filling."""
    c = signs(P)
    bd = outer(cells, c)
    assert set(bd) == facets(P)
    achieved = defaultdict(set)
    for mesh in fillings(c, bd):
        for four, pairing in pairings(mesh, bd):
            achieved[four].add(pairing)
    result = Counter()
    for marks in combinations(sorted(bd), 4):
        actual = achieved[marks]
        answer = classify(P, cells, marks, validate=False)
        assert actual and (len(actual) == 1) == bool(answer), (
            P,
            cells,
            marks,
            actual,
            answer,
        )
        if answer:
            assert answer[1] in actual, (answer, actual)
        result[len(actual)] += 1
    return result


def family(w):
    # Use the unscaled parameter u=1/s. A determinant with two tips
    # vanishes at u=0 and has degree at most 2. All others are affine.
    for s in (20, 27, 28, 29, 30, 48, 1000):
        P = nine(s)
        result = classify(P, w.cells, w.marks)
        assert bool(result) == (s >= 29)
        for a, b, c, d in [(1, 2, 4, 7), (0, 2, 4, 8)]:
            assert (-1) ** a * det(P, a, b, c, d) == 16 * s * s * (s - 29)
        for a, b, c, d in [(1, 3, 5, 7), (0, 3, 5, 8)]:
            assert (-1) ** a * det(P, a, b, c, d) == 16 * s * s * (s - 27)
    minima = defaultdict(list)
    for f, d in w.wall.items():
        for i in set(range(9)) - set(f):
            # Remove s^2 for at most one tip, s otherwise.
            q = 1 if {7, 8}.issubset(set(f) | {i}) else 2
            values = [d * det(nine(s), *f, i) for s in (20, 21)]
            # The example has negative orientation on 0123.
            assert values[0] > 0 and values[1] * 20**q >= values[0] * 21**q
            intercept = Fraction(values[1], 21**q) - Fraction(values[0], 20**q)
            minima[q].append((intercept, Fraction(values[0], 20 ** (q + 1))))
    assert {k: tuple(map(min, zip(*v))) for k, v in minima.items()} == {
        1: (0, Fraction(4, 5)),
        2: (0, Fraction(8, 5)),
    }
    print("Nine-point supporting inequalities and switch threshold verified.")


def repeated_site_test():
    """An arm of length two cannot count as two tips at distinct sites."""
    data = windows()
    P = eight()[:7]
    tests = [
        ("N", P + [(650, -130, 1)]),
        ("N", [tuple(299 * v for v in row) for row in P] + [(197900, -36000, 140)]),
        (
            "N",
            [
                (0, 0, 6),
                (0, 0, -6),
                (1, -5, 0),
                (5, -2, 0),
                (5, 2, 0),
                (1, 5, 0),
                (3, -4, 2),
                (3, -4, 1),
            ],
        ),
        ("O", P[:6] + [(715, 0, 2), (718, 0, 1)]),
        (
            "O",
            [
                (0, 0, 5),
                (0, 0, -5),
                (1, -5, 0),
                (3, -4, 0),
                (3, 4, 0),
                (1, 5, 0),
                (4, 0, 3),
                (4, -1, 2),
            ],
        ),
    ]
    for tag, Q in tests:
        w = data[tag]
        _, guards, one, two = next(r for r in switches() if r[0] == tag)
        assert not guards
        orient = sign(det(Q, 0, 1, 2, 3))
        table = {c: (s * orient,) for c, s in signs(Q).items()}
        assert set(w.wall) == facets(Q)
        check_route(w, table, one, two)
        assert all(compatible(t, u, Q) for t, u in combinations(one + two, 2))
        assert sum(abs(det(Q, *t)) for t in one + two) == sum(
            abs(det(Q, 0, *f)) for f in w.wall
        )
        assert classify(Q, None, w.marks) is None
        for T in permutations(w.cells):
            assert classify(Q, T, w.marks, validate=False) is None
        for T in (w.cells, tuple(reversed(w.cells))):
            assert classify(Q, T, w.marks) is None
    print("N and O passed on five inputs in all 120 tree orders.")


def main(write=False):
    repeated_site_test()
    data = windows()
    family(data["W"])
    replay(eight(), data["T"], 94, write)
    replay(nine(30), data["W"], 597, write)
    total = Counter()
    for m in range(3, 6):
        P = [(0, 0, 1), (0, 0, -1)] + [
            (8 + i * (m - i), 2 * i - m, 0) for i in range(m + 1)
        ]
        T = [(0, 1, i + 2, i + 3) for i in range(m)]
        total.update(compare(P, T))
    total.update(compare(eight(), data["T"].cells))
    for n in (5, 6, 7):
        total.update(compare(*stacked(n, 1)))
    print("Direct comparison by number of pairings", sorted(total.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    main(parser.parse_args().write)
