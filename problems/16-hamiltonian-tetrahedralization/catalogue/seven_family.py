"""Replay the surface and path certificates for the infinite seven-edge family."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

from aedge16 import has_spanning_cycle
from edge_budget import primal_facets
from verify import COUNTS, HERE, check


QUAD = {1, 4, 5, 10}
PATH = [0, 2, 6, 11, 17, 18, 12, 19, 24, 23, 27, 22, 26, 30, 35,
        29, 34, 39, 40, 41, 36, 31, 32, 37, 38, 33, 28, 25, 20, 13,
        7, 8, 3, 9, 15, 14, 21, 16]


def seed(path):
    data = path.read_bytes()
    name = 'nonham42m4.pc'
    expected = {key: value for value, key in
                (row.split() for row in (HERE / 'inputs.sha256').read_text().splitlines())}
    check(sha256(data).hexdigest() == expected[name], 'incorrect input digest')
    header = b'>>planar_code<<'
    size = 1 + 4 * 42
    check(data.startswith(header) and len(data) == len(header) + COUNTS[42]*size,
          'invalid catalogue record count')
    start = len(header) + 131*size
    record = data[start:start+size]
    check(record[0] == 42 and all(record[i] == 0 for i in range(4, size, 4)),
          'invalid rotation record')
    graph = [tuple(v-1 for v in record[j:j+3]) for j in range(1, size, 4)]
    check(not has_spanning_cycle(graph), 'seed boundary has a spanning cycle')
    facets, vertices = primal_facets(graph)
    check(vertices == 23 and {i for i, f in enumerate(facets) if 3 in f} == QUAD,
          'unexpected marked vertex')
    marked = {frozenset(facets[i]) for i in QUAD}
    expected = {frozenset((pole, a, b)) for pole in (0, 7) for a, b in ((1, 3), (3, 6))}
    check(marked == expected, 'incorrect ladder labels')
    check(7 in facets[16] and 6 in facets[16], 'incorrect tail contact')
    return facets


def expanded_instance(facets, k):
    """Retain the marked vertex at the left and put all new columns on its right."""
    rim = [1, 3, *range(23, 23+2*k), 6]
    outside = {i: frozenset(f) for i, f in enumerate(facets) if i not in QUAD}
    patches = {(pole, j): frozenset((pole, a, b)) for pole in (0, 7)
               for j, (a, b) in enumerate(zip(rim, rim[1:]))}
    surface = outside | patches
    boundary = set(surface.values())
    check(len(surface) == len(boundary) == 42+4*k, 'duplicated or missing triangle')
    edges = Counter(e for f in boundary for e in combinations(sorted(f), 2))
    check(set(edges.values()) == {2}, 'wrong boundary-edge incidence')
    vertices = set.union(*(set(f) for f in boundary))
    check(len(vertices) == 23+2*k and len(vertices)-len(edges)+len(boundary) == 2,
          'incorrect vertex count or Euler characteristic')
    degree = sum(7 in e for e in edges)
    check(len(vertices)-1-degree == 7, 'pulling apex 7 has wrong interior-edge count')
    order = PATH.copy()
    rows = (7, 0)
    for j in reversed(range(2, len(rim)-1)):
        order.extend((pole, j) for pole in rows)
        rows = rows[::-1]
    check(len(order) == len(set(order)) and
          set(order) == {key for key, f in surface.items() if 3 not in f},
          'the pulling path does not cover exactly the required facets')
    check(all(len(surface[a] & surface[b]) == 2 for a, b in zip(order, order[1:])),
          'nonadjacent pulling facets')
    return len(order)


if __name__ == '__main__':
    facets = seed(Path(sys.argv[1]))
    for k in (0, 1, 2, 5, 32):
        print(f'k={k}, n={23+2*k}, seven-edge cone, '
              f'Hamiltonian cone with {expanded_instance(facets, k)} cells')
