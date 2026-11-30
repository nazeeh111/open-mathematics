"""Find bad-law expressions for mixed two-origin words in three permutation actions."""

import argparse
import json
from pathlib import Path
from random import Random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "lines80"))
from twisted import model as twisted_model
from search import Basis, I, MUL, affine_elements, columns, matrix, rows, scalar, table
from affine import add, pair, row_from_orbits


def determinant(a):
    return MUL[a & 3][a >> 6] ^ MUL[a >> 2 & 3][a >> 4 & 3]


def product_model(colors, signed=False):
    complement = [h for h in range(256) if determinant(h) == 1]
    if colors == 5:
        labels = [1, 4, 5, 6, 7]

        def color_action(h, v):
            w = columns(table[h][matrix((v, 0))])[0]
            return min(scalar(s, w) for s in range(1, 4)), 1
    else:
        subgroup = {I}
        for _ in range(4):
            subgroup |= {table[22][u] for u in subgroup}
        assert len(subgroup) == 5
        normalizer = [h for h in complement if
                      {table[h][u] for u in subgroup} == {table[u][h] for u in subgroup}]
        assert len(normalizer) == 10
        representatives = {}
        labels = []
        for h in (I, *complement):
            if h not in representatives:
                labels.append(h)
                for u in normalizer:
                    representatives[table[h][u]] = h, (1 if u in subgroup else -1)

        def color_action(h, v):
            return representatives[table[h][v]]
    index = {v: i for i, v in enumerate(labels)}
    assert len(labels) == colors

    def column_action(h, v):
        return columns(table[h][matrix((v, 0))])[0]

    def perm(a, h):
        a1, a2 = columns(a)
        value = [column_action(h, v) for v in range(16)]
        first = [a1 ^ w for w in value]
        colors_after = [color_action(h, c) for c in labels]
        second = [(16 + 16 * index[c] + (a2 ^ w), sign)
                  for c, sign in colors_after for w in value]
        if signed:
            return [(i, 1) for i in first] + second
        return first + [j for j, _ in second]

    return perm, [16 + 16 * i for i in range(colors)]


def model(kind):
    if kind in (5, 6, 7):
        return product_model(5 if kind == 5 else 6, signed=kind == 7)
    perm, origins = twisted_model(False)

    def combined(a, h):
        a1 = columns(a)[0]
        natural = [a1 ^ columns(table[h][matrix((v, 0))])[0] for v in range(16)]
        return natural + [16 + j for j in perm(a, h)]

    return combined, [16 + i for i in origins]


def signed_rows(permutation):
    orbits = []
    for i in range(len(permutation)):
        sequence = []
        sign = 1
        for _ in range(4):
            sequence.append((i, sign))
            i, sign_change = permutation[i]
            sign *= sign_change
        orbits.append(sequence)

    def make_row(tag, i, j):
        first, second = orbits[i], orbits[j]
        if tag in ("comm", "shear"):
            return row_from_orbits(tag, [k for k, _ in first],
                                   [k for k, _ in second], j)
        if tag == "one":
            word = first
        elif tag == "two":
            word = [x for a in first for x in (a, a)]
        else:
            word = [x for a in zip(first, second) for x in a]
        lo = hi = 0
        for position, (j, sign) in enumerate(word):
            bit = 1 << j
            lo, hi = add((lo, hi), (bit, bit if sign < 0 else 0))
            for i, other_sign in word[:position]:
                if i != j:
                    bit = 1 << pair(min(i, j), max(i, j))
                    negative = (sign != other_sign) != (i > j)
                    lo, hi = add((lo, hi), (bit, bit if negative else 0))
        return lo, hi

    return make_row


def search(kind):
    perm, origins = model(kind)
    basis = Basis()
    torus = perm(0, 194)
    collect_rows = signed_rows if kind == 7 else rows
    if kind == 7:
        torus = [j for j, _ in torus]
    colors = []
    seen = set()
    for i, origin in enumerate(origins):
        if origin not in seen:
            seen.update((origin, torus[origin], torus[torus[origin]]))
            colors.append(i)
    print("model", kind, "color orbit representatives", colors, flush=True)
    targets = {}
    for shift in (I, 66) if kind == 0 else (I,):
        ground = collect_rows(perm(shift, I))
        for color in colors:
            targets[f"{shift}:{color}"] = ground("pair", 0, origins[color])
    certificates = {}
    bad = list(affine_elements())
    rng = Random(2049160 + kind)
    cache = {}
    size = len(perm(0, I))
    for count in range(1, 40001):
        a, h = rng.choice(bad)
        i, j = (rng.randrange(size) for _ in range(2))
        tag = rng.choice(("one", "two", "pair", "pair", "comm", "shear"))
        if (a, h) not in cache:
            cache[a, h] = collect_rows(perm(a, h))
        basis.insert(cache[a, h](tag, i, j), (tag, a, h, i, j))
        if count % 500:
            continue
        for key, target in targets.items():
            if key not in certificates:
                certificate = basis.certificate(target)
                if certificate is not None:
                    certificates[key] = certificate
                    print("model", kind, "target", key, "killed with", len(certificate),
                          "terms after", count, "rows", flush=True)
        if len(certificates) == len(targets):
            return certificates
    raise RuntimeError(f"model {kind} unresolved after {count} rows")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=(0, 5, 6, 7), type=int)
    args = parser.parse_args()
    certificate = search(args.kind)
    (HERE / f"model-{args.kind}.json").write_text(
        json.dumps(certificate, separators=(",", ":")) + "\n")
