"""Check exact Hamiltonian mesh size 28 for the seven-edge seed."""
from itertools import combinations
from pathlib import Path
import sys

from minimum_seed import covers, dual_path, fillings
from seven_family import seed
from verify import check


RING = (4, 8, 12, 15, 13)
ORDER = [3, 0, 1, 4, 9, 15, 14, 8, 7, 2, 6,
         (4, 7, 8, 12), (4, 8, 10, 12), (4, 10, 12, 15),
         (4, 10, 13, 15), (4, 7, 13, 15), (4, 7, 12, 15),
         27, 31, 32, 37, 38, 39, 40, 35, 30, 36, 41]


def formal_expansions(cells):
    """Every abstract 2-to-3 move; positive volume is a separate requirement."""
    faces = {}
    edges = set()
    for cell in cells:
        for f in combinations(sorted(cell), 3):
            faces.setdefault(f, []).append(cell)
        edges.update(combinations(sorted(cell), 2))
    for f, pair in faces.items():
        if len(pair) == 2:
            e = tuple(sorted((pair[0] | pair[1])-set(f)))
            if e not in edges:
                patch = {frozenset((*e, a, b)) for a, b in combinations(f, 2)}
                yield (f, e), sorted(cells.difference(pair) | patch, key=sorted)


def verify(path):
    facets = seed(path)
    base = {j: frozenset((*f, 7)) for j, f in enumerate(facets) if 7 not in f}
    old = set(base.values())
    candidates = covers(facets, 7)
    check(len(candidates) == 1, 'not a unique seven-edge cover')
    tets, _ = fillings(facets, candidates[0])
    check(set(map(frozenset, tets)) == old and len(old) == 27 and not dual_path(tets),
          'unexpected 27-cell candidates or a 27-cell Hamiltonian path')
    successful = {move for move, cells in formal_expansions(old) if dual_path(cells)}
    check(successful == {((7, 8, 10), (4, 12)), ((7, 10, 12), (8, 15))},
          'unexpected abstract one-flip repairs')
    rim_sides = list(zip(RING, RING[1:] + RING[:1]))
    hull_triangles = set(map(frozenset, facets))
    hull_edges = {frozenset(e) for f in facets for e in combinations(f, 2)}
    check(all(frozenset((10, a, b)) in hull_triangles for a, b in rim_sides) and
          all(frozenset((7, a)) in hull_edges for a in RING), 'unverified chamber sides')
    removed = {c for c in old if 10 in c}
    check(removed == {frozenset((7, 10, a, b)) for a, b in rim_sides},
          'unexpected chamber cells')
    fan = [frozenset((4, a, b, pole)) for a, b in zip(RING[1:-1], RING[2:])
           for pole in (7, 10)]
    repaired = (old - removed) | set(fan)
    order = [base[i] if isinstance(i, int) else frozenset(i) for i in ORDER]
    check(len(set(order)) == len(order) == len(repaired) == 28 and
          set(order) == repaired and all(len(a & b) == 3 for a, b in zip(order, order[1:])),
          'incorrect Hamiltonian repair certificate')
    for k in (1, 2, 5, 32):
        rim = [3, *range(23, 23 + 2*k), 6]
        columns = [frozenset((7, 0, a, b)) for a, b in zip(rim, rim[1:])]
        expanded_order = [expanded for cell in order
                          for expanded in (columns if cell == base[4] else [cell])]
        expanded_mesh = (repaired - {base[4]}) | set(columns)
        check(len(expanded_order) == len(expanded_mesh) == 28 + 2*k and
              set(expanded_order) == expanded_mesh and
              all(len(a & b) == 3 for a, b in zip(expanded_order, expanded_order[1:])),
              'incorrect expanded-family path')
    print('Expanded paths passed for k = 1, 2, 5, 32.')
    print('Unique seven-edge cover; its only 27 cells have no Hamiltonian path.')
    print('Two combinatorial one-flip repairs. Rim-4 chamber pulling certifies 28 cells.')


if __name__ == '__main__':
    verify(Path(sys.argv[1]))
