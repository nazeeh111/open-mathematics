"""Exact small-subset flattening certificates for the 48-term DPS scheme."""
import itertools
import json
import random
from collections import defaultdict
from fractions import Fraction
from pathlib import Path


def mod3(value):
    q = Fraction(value)
    return q.numerator * pow(q.denominator, -1, 3) % 3


def pack(vector):
    return (sum(1 << i for i, v in enumerate(vector) if v % 3 == 1),
            sum(1 << i for i, v in enumerate(vector) if v % 3 == 2))


def plus(x, y):
    a, b = x
    c, d = y
    return ((a & ~(c | d)) | (c & ~(a | b)) | (b & d),
            (b & ~(c | d)) | (d & ~(a | b)) | (a & c))


def rank(rows):
    pivots = {}
    for row in rows:
        while any(row):
            pivot = (row[0] | row[1]).bit_length() - 1
            if row[1] >> pivot:
                row = row[::-1]
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row = plus(row, pivots[pivot][::-1])
    return len(pivots)


def minimal(masks):
    kept = []
    for mask in sorted(masks, key=int.bit_count):
        if not any(mask & m == m for m in kept):
            kept.append(mask)
    return kept


def short_circuits(vectors):
    # Any relation of weight <= 6 splits into two disjoint signed sums
    # of weight <= 3 with the same value, after negating one side.
    seen = defaultdict(list)
    supports = set()
    for size in range(4):
        for indices in itertools.combinations(range(len(vectors)), size):
            mask = sum(1 << j for j in indices)
            for signs in itertools.product((1, -1), repeat=size):
                value = (0, 0)
                for j, sign in zip(indices, signs):
                    value = plus(value, vectors[j][::sign])
                bucket = seen[value]
                for old in bucket:
                    if old & mask == 0 and old != mask:
                        supports.add(old | mask)
                bucket.append(mask)
    return minimal(supports)


def koszul_rank(axes, subset, axis, projection):
    # Blocks of a 3x3 skew matrix act by the cross product with projected u.
    # Tensor each block with w v^T and sum over the selected terms.
    matrix = [[0] * 48 for _ in range(48)]
    for term in subset:
        u, v, w = (axes[(axis+j) % 3][term] for j in range(3))
        a, b, c = [sum(x*y for x, y in zip(row, u)) % 3 for row in projection]
        for i, block in enumerate(((0, -c, b), (c, 0, -a), (-b, a, 0))):
            for j, scalar in enumerate(block):
                if scalar:
                    for h, x in enumerate(w):
                        if x:
                            for k, y in enumerate(v):
                                matrix[16*i+h][16*j+k] += scalar*x*y
    return rank(map(pack, matrix))


def main():
    terms = json.loads(Path(__file__).with_name('baseline48.json').read_text())
    axes = [[[mod3(x) for x in v] for v in axis] for axis in zip(*terms)]
    joint = [0]
    for i in range(3):
        left, right = axes[(i+1) % 3], axes[(i+2) % 3]
        products = [pack([x*y for x in u for y in v]) for u, v in zip(left, right)]
        assert rank(products) == len(terms)
        circuits = short_circuits(list(map(pack, axes[i])))
        print('Axis', i+1, 'minimal dependencies by size',
              {s: sum(m.bit_count() == s for m in circuits) for s in range(1, 7)})
        joint = minimal({a | b for a in joint for b in circuits if (a | b).bit_count() <= 6})
    print('Jointly dependent minimal supports:', len(joint))
    assert len(joint) == 32
    for mask in sorted(joint):
        subset = [i for i in range(len(terms)) if mask >> i & 1]
        assert len(subset) == 6
        rng = random.Random(mask)
        for attempt in range(120):
            projection = [[rng.randrange(3) for _ in range(16)] for _ in range(3)]
            score = koszul_rank(axes, subset, attempt % 3, projection)
            if score > 2*(len(subset)-1):
                break
        assert score > 2*(len(subset)-1), subset
        print([i+1 for i in subset], 'Koszul rank', score, 'trial', attempt+1)


if __name__ == '__main__':
    main()
