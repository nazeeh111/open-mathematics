"""Search for an exact bad-law expression on the local line-residue orbit."""

import argparse
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "affine256"))
from affine import Basis, I, MUL, PRIME, affine_elements, row_from_orbits, table


def matrix(columns):
    left, right = columns
    return (left & 3) | ((right & 3) << 2) | ((left & 12) << 2) | ((right & 12) << 4)


def columns(a):
    return (a & 3) | ((a >> 2) & 12), ((a >> 2) & 3) | ((a >> 4) & 12)


def scalar(s, v):
    return MUL[s][v & 3] | (MUL[s][v >> 2] << 2)


def model():
    vectors = (0, 1, 4, 5)
    scalars = range(2)
    lines = {}
    for vector in vectors:
        if vector:
            line = frozenset(scalar(s, vector) for s in scalars)
            lines[min(line - {0})] = line

    residues = {
        key: {v: min(v ^ w for w in line) for v in vectors}
        for key, line in lines.items()
    }

    def act_vector(h, v):
        return columns(table[h][matrix((v, 0))])[0]

    def key(v):
        return min(scalar(s, v) for s in scalars if s)

    points = [(u, v, w) for u in lines for v, w in
              product(sorted(set(residues[u].values())), repeat=2)]
    indexes = {point: i for i, point in enumerate(points)}

    def permutation(a, h):
        al, ar = columns(a)
        answer = []
        for u, v, w in points:
            k = key(act_vector(h, u))
            left = residues[k][al ^ act_vector(h, v)]
            right = residues[k][ar ^ act_vector(h, w)]
            answer.append(indexes[(k, left, right)])
        return answer

    o, p = indexes[(1, 0, 0)], indexes[(4, 0, 0)]
    return points, permutation, o, p


def rows(permutation):
    points = range(len(permutation))
    orbits = [(i, permutation[i], permutation[permutation[i]],
               permutation[permutation[permutation[i]]]) for i in points]
    return lambda tag, i, j: row_from_orbits(tag, orbits[i], orbits[j], j)


def search(output):
    points, permutation, o, p = model()
    basis = Basis()
    target = rows(permutation(I, I))("pair", o, p)
    assert not target[0]
    bad = [(a, h) for a, h in affine_elements() if a in PRIME and h in PRIME]
    size = len(points)
    assert size == 12
    count = 0
    for a, h in bad:
        row = rows(permutation(a, h))
        for i in range(size):
            specs = [(t, i, i) for t in ("one", "two")]
            specs += [("shear", i, j) for j in range(size)]
            specs += [(t, i, j) for j in range(i + 1, size) for t in ("pair", "comm")]
            for tag, i, j in specs:
                basis.insert(row(tag, i, j), (tag, a, h, i, j))
                count += 1
        certificate = basis.certificate(target)
        if certificate is None:
            continue
        output.write_text(json.dumps(certificate, separators=(",", ":")) + "\n")
        print(size, "points, target killed with", len(certificate), "terms after", count,
              "rows, ranks", len(basis.units), len(basis.evens), flush=True)
        return
    raise RuntimeError("no membership certificate on the local orbit")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    search(args.output)
