"""Tomography of a 216-dimensional five-site support from three-site errors.

Use the conventions in flag_tomography.md. Matrix elimination is in F_97.
"""
from collections import defaultdict
from itertools import product

import numpy as np
from flag_extension import P, table


LABELS = tuple(product(range(6), repeat=2))
PERM = (34, 32, 11, 4, 17, 2, 20, 23, 25, 26, 12, 7, 14, 15, 29, 5, 10, 16,
        6, 21, 22, 28, 3, 33, 18, 9, 31, 8, 35, 27, 1, 30, 19, 13, 0, 24)
ROOT = next(k for k in range(2, P) if pow(k, 3, P) == P-1 and pow(k, 2, P) != 1)
PHASE = np.array([pow(ROOT, i, P) for i in range(6)], dtype=np.int64)


def label(x, z):
    return 6*(x % 6) + z % 6


def base_compressions():
    """Vectorized V* (P_a ⊗ P_b ⊗ P_c) V, omitting its common normalization."""
    differences = defaultdict(list)
    entries = table()
    for bra, coeff_bra in entries:
        for ket, coeff_ket in entries:
            shift = tuple((bra[i]-ket[i]) % 6 for i in range(3))
            differences[shift].append((6*bra[3]+ket[3], coeff_bra*coeff_ket, ket[:3]))
    matrices = np.zeros((36, 36, 36, 36), dtype=np.int64)
    for shifts, terms in differences.items():
        indices, coefficients, words = map(np.array, zip(*terms))
        for powers in product(range(6), repeat=3):
            key = tuple(label(x, z) for x, z in zip(shifts, powers))
            row = np.zeros(36, dtype=np.int64)
            np.add.at(row, indices, coefficients*PHASE[words @ powers % 6])
            matrices[key] = row % P
    return matrices


def kernel(rows):
    """Columns span the right kernel; verify them against the original rows."""
    a = rows.copy() % P
    pivots = []
    for i in range(a.shape[1]):
        n = len(pivots)
        candidates = np.flatnonzero(a[n:, i])
        if not len(candidates):
            continue
        k = n+int(candidates[0])
        a[[n, k]] = a[[k, n]]
        a[n] = a[n]*pow(int(a[n, i]), -1, P) % P
        factors = a[:, i].copy()
        factors[n] = 0
        a = (a-factors[:, None]*a[n]) % P
        pivots.append(i)
    free = [i for i in range(a.shape[1]) if i not in pivots]
    out = np.zeros((a.shape[1], len(free)), dtype=np.int64)
    out[free, np.arange(len(free))] = 1
    out[pivots] = (-a[:len(pivots), free]) % P
    assert not np.any(rows @ out % P)
    return out


def main():
    assert sorted(PERM) == list(range(36))
    matrices = base_compressions()
    single = [kernel(np.vstack([np.eye(6, dtype=np.int64).ravel(),
                                matrices[k, :, 0], matrices[k, 0, :]]))
              for k in range(36)]
    errors = [e for e in product(range(36), repeat=3) if sum(x != 0 for x in e) == 2]
    sample = [errors[(997*i+23) % len(errors)] for i in range(400)]
    e0, e1, e2 = np.array(sample).T
    ex, ez = e0//6, e0 % 6
    for dx, dz in LABELS[1:]:
        blocks = []
        for u, (ux, uz) in enumerate(LABELS):
            v = label(ux+dx, uz+dz)
            ax, az = LABELS[PERM[v]]
            bx, bz = LABELS[PERM[u]]
            basis = single[label(bx-ax, bz-az)]
            if not basis.shape[1]:
                continue
            key = 6*((ex+bx-ax) % 6)+(ez+bz-az) % 6
            data = matrices[key, e1, e2] @ basis % P
            data = data*PHASE[(az*(ax-ex-bx)+ez*bx) % 6, None] % P
            blocks.append(np.vstack([data*PHASE[dz*ux % 6], data*PHASE[dx*uz % 6]]) % P)
        rows = np.hstack(blocks) if blocks else np.zeros((800, 0), dtype=np.int64)
        # Try a smaller prefix first, using the remainder if necessary.
        residual = kernel(rows[np.r_[:180, 400:580], :])
        if residual.shape[1]:
            residual = kernel(rows @ residual % P)
        assert residual.shape[1] == 0, (dx, dz)
        print((dx, dz), rows.shape[1], "residual dimensions eliminated")
    print("Full three-site compression rank:", 216**2)


if __name__ == '__main__':
    main()
