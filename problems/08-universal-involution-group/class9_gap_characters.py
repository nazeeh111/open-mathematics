"""Test rank-one additions to the known class-nine quotient on marker fibres."""

import argparse
from collections import defaultdict
from functools import cache

from bilinear_residual import Group, inverses, residual_module
from first_residual_module import permute


def insert(basis, value, payload):
    while value:
        pivot = value.bit_length() - 1
        old = basis.get(pivot)
        if old is None:
            basis[pivot] = value, payload
            return None
        value ^= old[0]
        payload ^= old[1]
    return payload


def coordinates(basis, vector):
    result = 0
    while vector:
        pivot = vector.bit_length() - 1
        row, payload = basis[pivot]
        vector ^= row
        result ^= payload
    return result


def rooted_images(words):
    group = Group()
    module = residual_module(group, group.dihedrals())
    inversion = inverses(group)
    marks = [edges[0] for edges in group.right_marks]
    size = len(group.units)

    @cache
    def move(h, v):
        return module.reduce(permute(v, group.left_action(h)))

    def multiply(x, y):
        return x[0] ^ move(x[1], y[0]), group.multiply(x[1], y[1])

    def inverse(x):
        h = inversion[x[1]]
        return move(h, x[0]), h

    def bracket(x, y):
        return multiply(multiply(inverse(x), inverse(y)), multiply(x, y))

    result = defaultdict(int)
    for root in range(1, 5):
        label = {
            i: (0, h) for i, h in zip((i for i in range(1, 5) if i != root), marks)
        }
        label[root] = (module.reduce(1), 0)
        for w in words:
            if w[-1] != root:
                continue
            value = label[w[0]]
            for i in w[1:-1]:
                value = bracket(value, label[i])
            v, h = value
            assert h == 0
            skew = module.reduce(v ^ permute(v, inversion))
            # The scalar marker equation removes the e coordinate.
            skew &= ~1
            result[w] ^= skew << (size * (root - 1))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tables")
    args = parser.parse_args()
    words = {}
    families = defaultdict(list)
    with open(args.tables) as source:
        for line in source:
            if line.startswith("C9Basis "):
                _, word, value = line.split()
                words[tuple(map(int, word))] = int(value)
            if line.startswith("C9Affine "):
                _, x, y, q, d = line.split()
                families[(x, y)].append((int(q), int(d)))
    assert len(words) == 32 and len(families) == 16
    assert all(len(rows) == 8 for rows in families.values())
    actual = rooted_images(words)
    images = {}
    image_basis = {}
    gap = []
    for word, value in words.items():
        assert insert(images, value, actual[word]) is None
        kernel = insert(image_basis, actual[word], value)
        if kernel is not None:
            gap.append(kernel)
    assert len(image_basis) == 24 and len(gap) == 8
    gap_basis = {}
    for i, value in enumerate(gap):
        assert insert(gap_basis, value, 1 << i) is None
    print("Known quotient/top-kernel ranks:", len(image_basis), len(gap))

    applicable = 0
    survivors = set(range(1, 1 << len(gap)))
    for pair, equations in sorted(families.items()):
        restricted = []
        rows = {}
        for q, d in equations:
            packed = q | (d << 32)
            in_gap = insert(rows, coordinates(images, q), packed)
            if in_gap is not None:
                c, defect = in_gap & ((1 << 32) - 1), in_gap >> 32
                assert coordinates(images, c) == coordinates(images, defect) == 0
                restricted.append(
                    (coordinates(gap_basis, c), coordinates(gap_basis, defect))
                )
        applicable += len(restricted)
        for mask in list(survivors):
            values = [
                ((mask & q).bit_count() % 2, (mask & d).bit_count() % 2)
                for q, d in restricted
            ]
            if any(d for _, d in values) and any(q != d for q, d in values):
                survivors.remove(mask)
        print(
            "Marker fibre, dimension over gap, surviving characters:",
            pair,
            len(restricted),
            len(survivors),
        )
    print(
        "Projected-gap directions tested and surviving characters:",
        applicable,
        len(survivors),
    )


if __name__ == "__main__":
    main()
