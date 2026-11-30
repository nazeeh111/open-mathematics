"""Test the class-two power laws on the order-96 affine subgroup's cosets."""

import argparse
from itertools import product
import json
from pathlib import Path

from affine import Basis, I, PRIME, affine_elements, row_from_orbits, table


def model(stabilizer):
    complement = [h for h in PRIME if table[h][h] == I or table[table[h][h]][h] == I]
    assert len(complement) == 6
    if stabilizer == 3:
        subgroup = [h for h in complement if table[table[h][h]][h] == I]
    elif stabilizer == 2:
        subgroup = [I, 69]
    else:
        raise ValueError(stabilizer)
    representatives = [I]
    coset = {h: 0 for h in subgroup}
    for h in complement:
        if h not in coset:
            j = len(representatives)
            representatives.append(h)
            for u in subgroup:
                coset[table[h][u]] = j
    assert len(coset) == 6
    points = list(product(PRIME, representatives))
    number = {x: i for i, x in enumerate(points)}

    def act(a, h, i):
        x, k = points[i]
        return number[a ^ table[h][x], representatives[coset[table[h][k]]]]

    def row(spec):
        tag, a, h, i, j = spec

        def orbit(point):
            out = []
            for _ in range(4):
                out.append(point)
                point = act(a, h, point)
            return out

        return row_from_orbits(tag, orbit(i), orbit(j), j)

    return points, row


def search(stabilizer, output):
    points, row = model(stabilizer)
    basis = Basis()
    target = row(("one", I, I, 0, 0))
    bad = [(a, h) for a, h in affine_elements() if a in PRIME and h in PRIME]
    used = 0
    for a, h in bad:
        for i in range(len(points)):
            specs = [(t, a, h, i, i) for t in ("one", "two")]
            specs += [("shear", a, h, i, j) for j in range(len(points))]
            specs += [(t, a, h, i, j) for j in range(i + 1, len(points))
                      for t in ("pair", "comm")]
            for spec in specs:
                basis.insert(row(spec), spec)
                used += 1
        certificate = basis.certificate(target)
        if certificate is not None:
            output.write_text(json.dumps(certificate, separators=(",", ":")) + "\n")
            print("points", len(points), "target eliminated by", len(certificate),
                  "terms after", used, "rows", "ranks", len(basis.units), len(basis.evens))
            return
    separator = basis.separator(target, len(points))
    output.write_text(json.dumps(separator, separators=(",", ":")) + "\n")
    print("points", len(points), "target outside exhaustive span of",
          used, "rows", "ranks", len(basis.units), len(basis.evens),
          "separator support", len(separator))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stabilizer", type=int, choices=(2, 3))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    search(args.stabilizer, args.output)
