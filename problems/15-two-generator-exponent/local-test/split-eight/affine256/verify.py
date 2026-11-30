"""Replay the positive permutation-kernel certificates without importing the search."""

import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path


IDENTITY = 65
BINARY = [a for a in range(256) if a & 170 == 0]


def gf4(a, b):
    c = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return c ^ (7 if c & 4 else 0)


def entries(a):
    return [(a >> (2 * i)) & 3 for i in range(4)]


def multiply(a, b):
    a, b = entries(a), entries(b)
    return sum((gf4(a[2 * i], b[j]) ^ gf4(a[2 * i + 1], b[j + 2]))
               << (4 * i + 2 * j) for i, j in product(range(2), repeat=2))


def determinant(a):
    w, x, y, z = entries(a)
    return gf4(w, z) ^ gf4(x, y)


def action(stabilizer):
    if stabilizer == 1:
        def apply(a, h, i):
            return a ^ multiply(h, i)
        return apply, 256

    complement = [h for h in BINARY if determinant(h) == 1]
    if stabilizer == 3:
        subgroup = [h for h in complement if multiply(h, multiply(h, h)) == IDENTITY]
    else:
        subgroup = [IDENTITY, 69]
    cosets = [frozenset(subgroup)]
    for h in complement:
        coset = frozenset(multiply(h, u) for u in subgroup)
        if coset not in cosets:
            cosets.append(coset)
    points = list(product(BINARY, cosets))
    indexes = {point: i for i, point in enumerate(points)}

    def apply(a, h, i):
        x, coset = points[i]
        return indexes[a ^ multiply(h, x), frozenset(multiply(h, u) for u in coset)]

    return apply, len(points)


def collect(sequence):
    counts = Counter()
    inversions = Counter()
    for j, sign in sequence:
        for i, count in counts.items():
            if i > j:
                inversions[(j, i)] += count * sign
        counts[j] += sign
    row = {(i, i): count for i, count in counts.items()}
    row.update({(i, j): counts[i] * counts[j] + 2 * inversions[(i, j)]
                for i in counts for j in counts if i < j})
    return {k: a % 4 for k, a in row.items() if a % 4}


def row(apply, a, h, tag, i, j):
    words = {
        "one": [(i, 1)],
        "two": [(i, 1), (i, 1)],
        "pair": [(i, 1), (j, 1)],
        "comm": [(i, -1), (j, -1), (i, 1), (j, 1)],
        "shear": [(i, 1)],
    }
    word = words[tag]
    expanded = []
    for _ in range(4):
        expanded.extend(word)
        word = [(apply(a, h, k), sign) for k, sign in word]
    result = collect(expanded)
    if tag == "shear":
        return {(min(k, j), max(k, j)): 2 for (k, l), value in result.items()
                if k == l and k != j and value & 1}
    return result


def verify(stabilizer, path):
    apply, size = action(stabilizer)
    result = Counter()
    data = json.loads(path.read_text())
    for coefficient, tag, a, h, i, j in data:
        assert 0 <= a < 256 and 0 <= h < 256 and 0 <= i < size and 0 <= j < size
        assert coefficient in (1, 2, 3) and determinant(h) == 1
        assert h != IDENTITY or determinant(a) == 0
        assert multiply(h, h) == IDENTITY
        if stabilizer != 1:
            assert a in BINARY and h in BINARY
        for k, value in row(apply, a, h, tag, i, j).items():
            result[k] += coefficient * value
    reduced = {k: a % 4 for k, a in result.items() if a % 4}
    translated = apply(IDENTITY, IDENTITY, 0)
    assert reduced == row(apply, IDENTITY, IDENTITY, "one", 0, 0)
    assert reduced == {(0, 0): 2, (0, translated): 2, (translated, translated): 2}
    print(f"Verified {len(data)} terms on {size} points. Target coordinates {sorted(reduced.items())}.")


def verify_separator(stabilizer, path):
    assert stabilizer in (2, 3)
    apply, size = action(stabilizer)
    weights = {}
    for i, j, a in json.loads(path.read_text()):
        assert 0 <= i <= j < size and a in (1, 2, 3) and (i, j) not in weights
        weights[i, j] = a

    def evaluate(a, h, tag, i, j):
        test = row(apply, a, h, tag, i, j)
        return sum(value * weights.get(k, 0) for k, value in test.items()) % 4

    count = 0
    for a, h in product(BINARY, repeat=2):
        if determinant(h) != 1 or multiply(h, h) != IDENTITY:
            continue
        if h == IDENTITY and determinant(a):
            continue
        for i in range(size):
            for tag in ("one", "two"):
                assert evaluate(a, h, tag, i, i) == 0
                count += 1
            for j in range(size):
                assert evaluate(a, h, "shear", i, j) == 0
                count += 1
            for j in range(i + 1, size):
                for tag in ("pair", "comm"):
                    assert evaluate(a, h, tag, i, j) == 0
                    count += 1
    assert evaluate(IDENTITY, IDENTITY, "one", 0, 0) == 2
    print(f"Verified {count} zero pairings on {size} points and target value 2.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stabilizer", type=int, choices=(1, 2, 3))
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--dual", action="store_true")
    args = parser.parse_args()
    if args.dual:
        verify_separator(args.stabilizer, args.certificate)
    else:
        verify(args.stabilizer, args.certificate)
