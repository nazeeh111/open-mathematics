"""Verify the marked-facet obstruction on McKay's smallest a-edge record."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

from edge_budget import primal_facets
from verify import check


def edges(path):
    return {tuple(sorted((a, b))) for a, b in zip(path, path[1:] + path[:1])}


def cycles(rotation):
    def extend(path):
        if len(path) == len(rotation):
            if 0 in rotation[path[-1]] and path[1] < path[-1]:
                yield edges(path)
            return
        # Each unvisited node needs two cycle neighbors, both outside the
        # saturated interior of this path.
        saturated = set(path[1:-1])
        if any(sum(w not in saturated for w in neighbors) < 2
               for v, neighbors in enumerate(rotation) if v not in path):
            return
        for v in rotation[path[-1]]:
            if v not in path:
                yield from extend(path + [v])

    yield from extend([0])


def has_spanning_cycle(graph):
    # In a cubic graph the complement of a Hamiltonian cycle is a perfect
    # matching. Enumerate the matchings and test connectivity of each complement.
    mates = {}

    def search():
        if len(mates) == len(graph):
            seen = {0}
            todo = [0]
            while todo:
                v = todo.pop()
                for w in graph[v]:
                    if w != mates[v] and w not in seen:
                        seen.add(w)
                        todo.append(w)
            return len(seen) == len(graph)
        candidates = [(v, [w for w in row if w not in mates])
                      for v, row in enumerate(graph) if v not in mates]
        v, available = min(candidates, key=lambda item: len(item[1]))
        for w in available:
            mates[v] = w
            mates[w] = v
            if search():
                return True
            del mates[v], mates[w]
        return False

    return search()


def joined_boundary(rotation):
    # Keep node 0 of K4 and replace nodes 1,2,3 by copies missing facet 3.
    result = [set() for _ in range(46)]
    marked = 3
    port_nodes = {}
    for branch in (1, 2, 3):
        labels = {v: 1 + 15*(branch-1) + index for index, v in
                  enumerate(v for v in range(16) if v != marked)}
        for v, label in labels.items():
            result[label].update(labels[w] for w in rotation[v] if w != marked)
        other_branches = [b for b in (1, 2, 3) if b != branch]
        for host, port in zip([0] + other_branches, [8, 0, 7]):
            port_nodes[branch, host] = labels[port]
    for a, b in combinations(range(4), 2):
        left = 0 if a == 0 else port_nodes[a, b]
        right = port_nodes[b, a]
        result[left].add(right)
        result[right].add(left)
    check(all(len(neighbors) == 3 for neighbors in result), "noncubic assembly")
    return [tuple(sorted(neighbors)) for neighbors in result]


def main(path):
    data = Path(path).read_bytes()
    check(sha256(data).hexdigest() ==
          "d184abc75bd7d3a57596bc259cd68987041f6afd9fa1a7f3c08e86b33d075098",
          "unexpected catalogue digest")
    check(data.startswith(b">>planar_code<<\x10") and len(data) == 80,
          "unexpected planar code header")
    rotation = []
    for i in range(16):
        row = data[16 + 4*i : 20 + 4*i]
        check(row[3] == 0, "wrong row terminator")
        rotation.append(tuple(v - 1 for v in row[:3]))
    all_cycles = list(cycles(rotation))
    forced = set.intersection(*all_cycles)
    check(bool(forced), "no compulsory edge")
    print("Hamiltonian cycles:", len(all_cycles), "compulsory edges:", sorted(forced))
    for node, neighbors in enumerate(rotation):
        families = {tuple(sorted(v for v in neighbors
                                 if tuple(sorted((node, v))) in cycle))
                    for cycle in all_cycles}
        print("Facet", node, "allowed pairs", sorted(families))
    joined = joined_boundary(rotation)
    check(not has_spanning_cycle(joined), "joined boundary has a spanning cycle")
    print("Joined boundary: 46 nodes, no Hamiltonian cycle")
    facets, size = primal_facets(rotation)
    apex = 5
    boundary_edges = {e for f in facets for e in combinations(f, 2)}
    spokes = [v for v in range(size) if v != apex and
              tuple(sorted((apex, v))) not in boundary_edges]
    available = {i for i, f in enumerate(facets) if apex not in f}
    cone_edges = {tuple(sorted((i, j))) for i in available
                  for j in rotation[i] if j in available}
    rings = [[1,4,9,10,5], [0,1,5,6,2], [5,6,11,14,10]]
    check(set.union(*(edges(ring) for ring in rings)) == cone_edges,
          "displayed cycles do not cover the cone dual")
    check(len(cone_edges) - len(available) + 1 == len(spokes) == 3,
          "unexpected dual rank or interior edge count")
    print("Primal vertices:", size, "cone cells:", len(available),
          "apex:", apex, "interior spoke tips:", spokes)


if __name__ == "__main__":
    main(sys.argv[1])
