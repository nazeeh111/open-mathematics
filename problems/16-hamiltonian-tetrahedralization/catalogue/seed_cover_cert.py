"""Regenerate the integer certificates embedded in lean/SeedCover.lean.

Usage: python3 seed_cover_cert.py nonham42m4.pc
Requires NumPy and SciPy/HiGHS for discovery. Lean checks the stored integer
certificates independently and needs neither Python nor an optimization solver.
Different optimal LP solutions can give different valid integer certificates.
"""
from itertools import combinations
from math import floor
from pathlib import Path
import sys

from scipy.optimize import linprog
from scipy.sparse import lil_matrix

from seven_family import seed


def code(edge):
    u, v = sorted(edge)
    return v * (v - 1) // 2 + u


def list_literal(items):
    return '[' + ','.join(map(str, items)) + ']'


def certificate(facets, boundary, forbidden):
    scale = 512
    rows = []
    for facet in facets:
        options = [{tuple(sorted((x, v))) for v in facet} - boundary
                   for x in range(23) if x not in facet]
        rows.append([] if any(not opt for opt in options) else
                    [opt for opt in options if forbidden not in opt])
    # Variables are one demand per row and a gain for each (row, missing edge).
    gains = sorted({(i, e) for i, row in enumerate(rows) for opt in row for e in opt})
    indices = {key: len(rows) + j for j, key in enumerate(gains)}
    edges = sorted({e for i, e in gains})
    matrix = lil_matrix((sum(map(len, rows)) + len(edges), len(rows) + len(gains)))
    rhs = []
    for i, row in enumerate(rows):
        for option in row:
            j = len(rhs)
            rhs.append(0)
            matrix[j, i] = 1
            for e in option:
                matrix[j, indices[i, e]] = -1
    for e in edges:
        j = len(rhs)
        rhs.append(1)
        for i in range(len(rows)):
            if (i, e) in indices:
                matrix[j, indices[i, e]] = 1
    bounds = [(0, None) if row else (0, 0) for row in rows] + [(0, None)] * len(gains)
    result = linprog([-1] * len(rows) + [0] * len(gains), A_ub=matrix.tocsc(),
                     b_ub=rhs, bounds=bounds, method='highs')
    assert result.success
    weights = {key: max(0, floor(scale * result.x[index] + 1e-8))
               for key, index in indices.items()}
    demands = [min((sum(weights[i, e] for e in opt) for opt in row), default=0)
               for i, row in enumerate(rows)]
    assert sum(demands) > 7 * scale
    assert all(sum(weights.get((i, e), 0) for i in range(len(rows))) <= scale for e in edges)
    # Row e's gain occupies ten bits at position 10*code(e). Base 2^10
    # accommodates every entry from 0 through 512. Lean recomputes all scores.
    packed = [sum(w << (10 * code(e)) for (k, e), w in weights.items() if i == k)
              for i in range(len(rows))]
    return (f'  ⟨{code(forbidden)}, #{list_literal(demands)},\n'
            f'   #[\n    ' + ',\n    '.join(hex(n) for n in packed) + ']⟩')


def main(path):
    facets = seed(path)
    boundary = {e for f in facets for e in combinations(f, 2)}
    required = sorted((u, v) for u, v in combinations(range(23), 2)
                      if 7 in (u, v) and (u, v) not in boundary)
    certs = [certificate(facets, boundary, e) for e in required]
    print('def facets : Array (List Nat) := #[\n  ' +
          ',\n  '.join(list_literal(f) for f in facets) + ']')
    print('def boundaryMask : Nat :=', hex(sum(1 << code(e) for e in boundary)))
    print('def required : List Nat :=', list_literal(code(e) for e in required))
    print('def certificates : List Certificate := [\n' + ',\n'.join(certs) + ']')


if __name__ == '__main__':
    main(Path(sys.argv[1]))
