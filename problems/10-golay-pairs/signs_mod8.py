"""Exact sign tests using the two low bits of the count of negative edges.

Run python3 signs_mod8.py LENGTH < certificates/LENGTH-selectors.tsv.
An unresolved high-dimensional space is reported as unknown.
"""
import argparse
from collections import Counter
from itertools import combinations
import sys


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def insert(basis, row):
    """Bit zero is the constant. Return False precisely for the equation 1=0."""
    while row > 1:
        pivot = row.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = row
            return True
        row ^= basis[pivot]
    return row == 0


def parametrization(variables, basis):
    """Express variables by affine forms, then transpose to origin and generators."""
    forms = {}
    dimension = 0
    for j in variables:
        if j + 1 in basis:
            row = basis[j + 1] ^ (1 << (j + 1))
            form = row & 1
            for i in positions(row >> 1):
                form ^= forms[i]
        else:
            dimension += 1
            form = 1 << dimension
        forms[j] = form
    return [sum(((f >> k) & 1) << j for j, f in forms.items())
            for k in range(dimension + 1)]


def evaluate(point, affine):
    result = affine[0]
    for j in positions(point):
        result ^= affine[j + 1]
    return result


def classify(n, s, t, limit):
    if not 0 < s < 1 << n or not 0 < t < 1 << n:
        raise ValueError("invalid selector width")
    u, v = s & ~t, s & t
    lags = []
    basis = {}
    for k in range(1, n):
        edges = (u & (u >> k)) | (v & (v >> k))
        if not edges:
            continue
        count = edges.bit_count()
        if count % 2:
            return "odd", 0
        target = count // 2
        if not insert(basis, ((edges ^ (edges << k)) << 1) | (target & 1)):
            return "parity", 0
        lags.append((k, edges, target))
    affine = parametrization(positions(s), basis)
    base, *gens = affine
    dim = len(gens)
    pairs = list(combinations(range(dim), 2))
    quadratic = {}
    for k, edges, target in lags:
        def second(point):
            count = ((point ^ (point >> k)) & edges).bit_count()
            return ((count ^ target) >> 1) & 1

        # The second bit of a sum of bits is the sum of their pairwise
        # products over F2. Each edge bit is affine in the free variables.
        c = second(base)
        linear = [second(base ^ g) ^ c for g in gens]
        row = c | sum(b << (1 + i) for i, b in enumerate(linear))
        for index, (i, j) in enumerate(pairs, dim + 1):
            coefficient = second(base ^ gens[i] ^ gens[j]) ^ c ^ linear[i] ^ linear[j]
            row |= coefficient << index
        if not insert(quadratic, row):
            return "mod8", 0

    # Eliminating quadratic terms can produce additional linear constraints.
    relations = {k: row for k, row in quadratic.items() if k <= dim}
    subspace = parametrization(range(dim), relations)
    remaining = len(subspace) - 1
    if remaining > limit:
        return "unknown", remaining
    for i in range(1 << remaining):
        signs = evaluate(evaluate(i, subspace), affine)
        if all(((signs ^ (signs >> k)) & edges).bit_count() == target
               for k, edges, target in lags):
            return "signs", signs
    return "exact", remaining


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--limit", type=int, default=12)
    args = parser.parse_args()
    counts = Counter()
    for line in sys.stdin:
        seed, s, t = line.split()
        status, value = classify(args.n, int(s, 16), int(t, 16), args.limit)
        print(seed, s, t, status, value, sep="\t")
        counts[status, value if status in {"unknown", "exact"} else None] += 1
    print(dict(counts), file=sys.stderr)
    sys.exit(any(status == "unknown" for status, _ in counts))
