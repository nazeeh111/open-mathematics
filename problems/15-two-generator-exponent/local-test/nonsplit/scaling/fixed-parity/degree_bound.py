#!/usr/bin/env python3
"""Compute a smaller permutation degree from the certificate's alternating form.

Write T=F2^d × Z/8 with cocycle 4B. If B+B^t has rank 2r, a totally
isotropic subspace U has dimension d-r (split off hyperbolic planes).
Lift each basis vector u individually to (u,2B(u,u)). These lifts commute
by isotropy and each squares to (0,4B(u,u)+4B(u,u))=1. Independence of
their vectors makes their subgroup K project isomorphically to U. The
three right permutations therefore descend to Q × (K\\T), of size
15360 * 2^(r+3); the residual scalar 4 at the identity fiber moves K.
All bad eighth powers still vanish, since the new action is a quotient.

Run directly for a summary or with --blocks for a CSV row for each
(matrix,edge type). B uses the BFS order of example.py. Rows of B+B^t
are independently rebuilt from the characteristic functions of planes.
"""
import argparse
from collections import Counter

from example import Example


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def isotropic_basis(rows):
    """Symplectic elimination, carrying each vector and its pairing covector."""
    pending = [(1 << i, a) for i, a in enumerate(rows)]
    basis = []
    while pending:
        u, au = pending.pop()
        basis.append((u, au))
        partner = next((j for j, (w, _) in enumerate(pending)
                        if (w & au).bit_count() % 2), None)
        if partner is None:
            continue
        v, av = pending.pop(partner)
        orthogonal = []
        for w, aw in pending:
            meet_u = (w & au).bit_count() % 2
            meet_v = (w & av).bit_count() % 2
            if meet_u:
                w, aw = w ^ v, aw ^ av
            if meet_v:
                w, aw = w ^ u, aw ^ au
            orthogonal.append((w, aw))
        pending = orthogonal
    return basis


def fiber_ranks(group, h, k):
    coordinates = sorted(range(256), key=lambda t: group.index[t, h])
    slot = {t: j for j, t in enumerate(coordinates)}
    neighbors = set()
    for p, plane in enumerate(group.planes):
        if group.beta[180 * p + 3 * group.matrices[h] + k] == '1':
            neighbors.symmetric_difference_update(plane)
    neighbors.discard(0)
    left, right, alternating = [], [], []
    for i, t in enumerate(coordinates):
        row = sum(1 << slot[t ^ s] for s in neighbors)
        lower = row & ((1 << i) - 1)
        left.append(lower)
        right.append(row ^ lower)
        alternating.append(row)
    r = rank(left)
    a = rank(alternating)
    c = rank(left + right)
    if r != rank(right) or a % 2 or not a <= c <= 2 * r:
        raise ValueError("inconsistent rank calculation")
    # Independently compare one column of the ordered form with the full
    # permutation implementation in its global 46,080-bit coordinates.
    j = 197
    sample = sum(1 << (3 * group.index[t, h] + k)
                 for i, t in enumerate(coordinates) if (left[j] >> i) & 1)
    if sample != group.preceding_mask(3 * group.index[coordinates[j], h] + k):
        raise ValueError("ordering differs from permutation model")
    basis = isotropic_basis(alternating)
    if rank(u for u, _ in basis) != 256 - a // 2:
        raise ValueError("incorrect isotropic dimension")
    for u, au in basis:
        direct = 0
        while u:
            bit = u & -u
            direct ^= alternating[bit.bit_length() - 1]
            u ^= bit
        if direct != au or any((v & au).bit_count() % 2 for v, _ in basis):
            raise ValueError("isotropic basis check failed")
    return r, a, c


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blocks", action="store_true")
    args = parser.parse_args()
    group = Example()
    totals = [0, 0, 0]
    histogram = Counter()
    if args.blocks:
        print("matrix,type,ordered_rank,alternating_rank,both_radical_codimension")
    for h in group.matrices:
        for k in range(3):
            ranks = fiber_ranks(group, h, k)
            histogram[ranks[1]] += 1
            totals = [s + t for s, t in zip(totals, ranks)]
            if args.blocks:
                print(h, k, *ranks, sep=',')
    print("rank(B), rank(B+B^t), common radical codimension:", *totals)
    print("alternating ranks and multiplicities:", sorted(histogram.items()))
    print("compressed degree: 15360 * 2^%d" % (3 + totals[1] // 2))


if __name__ == "__main__":
    main()
