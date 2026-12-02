"""Verify the realization-independent seven-edge threshold on one catalogue type."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

from aedge16 import has_spanning_cycle
from edge_budget import cover, primal_facets
from verify import COUNTS, HERE, check


def verify(path):
    data = Path(path).read_bytes()
    name = 'nonham42m4.pc'
    hashes = {key: value for value, key in
              (line.split() for line in (HERE / 'inputs.sha256').read_text().splitlines())}
    check(sha256(data).hexdigest() == hashes[name], 'wrong catalogue digest')
    header = b'>>planar_code<<'
    length = 169
    check(data.startswith(header) and len(data) == len(header) + COUNTS[42]*length,
          'unexpected record size')
    offset = len(header) + 131*length  # one-based record 132
    record = data[offset:offset+length]
    check(record[0] == 42 and all(record[j] == 0 for j in range(4, length, 4)),
          'invalid rotation record')
    graph = [tuple(w-1 for w in record[k:k+3]) for k in range(1, length, 4)]
    facets, size = primal_facets(graph)
    boundary_edges = {edge for f in facets for edge in combinations(f, 2)}
    degree = sum(7 in edge for edge in boundary_edges)
    check(size == 23 and degree == 15, 'unexpected primal degree')
    check(not has_spanning_cycle(graph), 'unexpected boundary Hamilton cycle')
    check(not cover(facets, size, 6), 'six-edge cover exists')
    path = [1,0,3,8,14,21,16,15,9,4,10,5,11,17,18,23,27,22,26,30,35,29,
            34,39,40,41,36,31,32,37,38,33,28,25,24]
    check(len(set(path)) == len(path) == 35 and
          set(path) == {j for j, tri in enumerate(facets) if 4 not in tri} and
          all(b in graph[a] for a, b in zip(path, path[1:])), 'bad cone path')
    print('23 vertices, non-Hamiltonian boundary, minimum 7 interior edges; '
          'verified 35-cell Hamiltonian cone from vertex 4')


if __name__ == '__main__':
    verify(sys.argv[1])
