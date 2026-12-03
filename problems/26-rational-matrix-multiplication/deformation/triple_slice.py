"""Bounded exact lower bound from higher wedges in a local paired span.

Read zero-based subsets from a census file. In a q-dimensional slice
space of a rank-r tensor, matrices of rank at most r+1-q must span the
entire space. Use wedge degrees from three through five.

Indeed, the slice coefficients in a hypothetical r-term representation
form a subspace of dimension q in Q^r. Row reduction gives a basis
supported on at most r-q+1 indices each. Conversely, in the original
paired span the Cauchy–Binet formula expresses the minors of order d as
the sum of the exterior product columns for d slots, weighted by the
product of their coefficients. Independence of the nonzero columns
therefore specifies which slot supports yield rank below d.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flips import load, rank_mod
from local_rank import pack, rank


def rref(vectors):
    pivots = {}
    for vector in vectors:
        row = list(map(Fraction, vector))
        for i, previous in sorted(pivots.items()):
            if row[i]:
                row = [a - row[i] * b for a, b in zip(row, previous)]
        pivot = next((i for i, x in enumerate(row) if x), None)
        if pivot is not None:
            row = [x / row[pivot] for x in row]
            for i, previous in pivots.items():
                if previous[pivot]:
                    pivots[i] = [a - previous[pivot] * b for a, b in zip(previous, row)]
            pivots[pivot] = row
    return dict(sorted(pivots.items()))


def det3(a, b, c, i, j, k):
    return (a[i] * (b[j] * c[k] - b[k] * c[j])
            - a[j] * (b[i] * c[k] - b[k] * c[i])
            + a[k] * (b[i] * c[j] - b[j] * c[i]))


def determinant(vectors, coordinates):
    if len(vectors) == 3:
        return det3(*vectors, *coordinates)
    a, *remaining = vectors
    return sum((-1)**j * a[i] * determinant(remaining, coordinates[:j] + coordinates[j+1:])
               for j, i in enumerate(coordinates) if a[i])


def wedge_columns(vectors, supports, degree):
    # The coordinate projection is injective on the rational span.
    coords = list(rref(vectors))
    indices = list(combinations(coords, degree))
    return [[determinant([vectors[i] for i in t], coords) for coords in indices]
            for t in supports]


def packed_outer(left, right):
    positive, negative = pack(left)
    a, b = 0, 0
    for i, r in enumerate(right):
        if r % 3 == 1:
            a |= positive << (i * len(left))
            b |= negative << (i * len(left))
        elif r % 3 == 2:
            a |= negative << (i * len(left))
            b |= positive << (i * len(left))
    return a, b


def allowed_masks(left, right, degree):
    n = len(left)
    supports = list(combinations(range(n), degree))
    columns = []
    forbidden = []
    for t, a, b in zip(supports, wedge_columns(left, supports, degree),
                       wedge_columns(right, supports, degree)):
        if any(a) and any(b):
            forbidden.append(sum(1 << i for i in t))
            columns.append(packed_outer(a, b))
    if rank(columns) != len(columns):
        return None
    candidates = []
    for mask in sorted(range(1 << n), key=int.bit_count, reverse=True):
        if any(mask & t == t for t in forbidden):
            continue
        if not any(mask & larger == mask for larger in candidates):
            candidates.append(mask)
    return candidates


def small_slice_span(coefficients, masks):
    n = len(coefficients[0])
    q = len(coefficients)
    generators = []
    for mask in masks:
        equations = [column for i, column in enumerate(zip(*coefficients))
                     if not mask >> i & 1]
        pivots = rref(equations)
        for i in range(q):
            if i not in pivots:
                generators.append([-pivots[j][i] if j in pivots else int(j == i)
                                   for j in range(q)])
    return len(rref(generators))


def analyze(terms):
    span_ranks = []
    checks = []
    for mode in range(3):
        output = [tuple(scale * x for x in factors[mode]) for factors, scale in terms]
        slice_space = list(rref(zip(*output)).values())
        q = len(slice_space)
        span_ranks.append(q)
        degree = len(terms) + 1 - q
        if not 3 <= degree <= 5:
            continue
        left, right = ([term[0][i] for term in terms] for i in ((mode+1)%3, (mode+2)%3))
        # Baseline coefficient vectors are unambiguous only for independent pairs.
        pairs = [[a*b for a in u for b in v] for u, v in zip(left, right)]
        if rank(map(pack, pairs)) != len(terms):
            checks.append((mode, "pair independence inconclusive"))
            continue
        masks = allowed_masks(left, right, degree)
        if masks is None:
            checks.append((mode, "wedge independence inconclusive"))
            continue
        dimension = small_slice_span(slice_space, masks)
        checks.append((mode, q, dimension, len(masks)))
        if dimension < q:
            return True, checks
    return False, (span_ranks, checks)


def signed_slice_witnesses(terms):
    factors = [[vectors[mode] for vectors, _ in terms] for mode in range(3)]
    coordinates = [tuple(rref(vectors)) for vectors in factors]
    axes = [[tuple(vector[i] for i in coords) for vector in axis]
            for axis, coords in zip(factors, coordinates)]
    denominator = lcm(*(scale.denominator for _, scale in terms))
    for mode in range(3):
        a, b, c = axes[mode:] + axes[:mode]
        width = len(c[0])
        matrices = [[int(scale * denominator) * x * y for x in u for y in v]
                    for u, v, (_, scale) in zip(b, c, terms)]
        basis = []
        histogram = Counter()
        for dual in product((0, 1, -1), repeat=len(a[0])):
            if next((x for x in dual if x), 0) != 1:
                continue
            weights = [sum(x * y for x, y in zip(dual, vector)) for vector in a]
            entries = [sum(x * y for x, y in zip(weights, column))
                       for column in zip(*matrices)]
            matrix = [entries[i:i+width] for i in range(0, len(entries), width)]
            if rank_mod(matrix, 3) <= 4 and (r := len(rref(matrix))) <= 4:
                histogram[r] += 1
                if len(basis) < len(a[0]) and len(rref([*basis, dual])) > len(basis):
                    basis.append(dual)
        print("Signed slices", mode, "coordinates", coordinates[mode],
              "counts", dict(sorted(histogram.items())), "independent duals", basis, flush=True)


def synthetic():
    unit = [[int(i == j) for i in range(10)] for j in range(10)]
    terms = [((tuple(i**e for e in range(8)), e_i, e_i), 1)
             for i, e_i in enumerate(unit)]
    certified, tests = analyze(terms)
    assert certified and tests == [(0, 8, 0, 45)]
    print("Synthetic diagonal ten-term tensor:", tests)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=Path, nargs="?")
    parser.add_argument("subsets", type=Path, nargs="?")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--signed-slices", action="store_true",
                        help="also print exact rank-at-most-four signed slice witnesses")
    args = parser.parse_args()
    synthetic()
    if args.seed is None:
        return
    assert args.subsets is not None
    terms = load(args.seed)
    bins = Counter()
    for line in args.subsets.read_text().splitlines()[:args.limit]:
        indices = list(map(int, line.split("#", 1)[0].split()))
        assert 8 <= len(indices) <= 12 and sorted(set(indices)) == indices
        subset = [terms[i] for i in indices]
        certified, tests = analyze(subset)
        bins[certified] += 1
        print(indices, certified, tests, flush=True)
        if args.signed_slices:
            signed_slice_witnesses(subset)
    print("Certified:", bins[True], "unresolved:", bins[False])


if __name__ == "__main__":
    main()
