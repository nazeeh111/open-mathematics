"""Independent path replay on three spherical five-row maps; standard Python."""
from functools import lru_cache


def replay(rotations):
    # A row lists edge names in cyclic order; each name occurs on two rows.
    owners = {}
    adj = {}
    for v, row in enumerate(rotations):
        for i, edge in enumerate(row):
            node = (v, i)
            adj[node] = {(v, (i - 1) % len(row)), (v, (i + 1) % len(row))}
            owners.setdefault(edge, []).append(node)
    for a, b in owners.values():
        adj[a].add(b)
        adj[b].add(a)
    for omitted in range(5):
        nodes = frozenset(v for v in adj if v[0] != omitted)

        @lru_cache(None)
        def path(v, left):
            if not left:
                return (v,)
            for w in adj[v] & left:
                tail = path(w, left - {w})
                if tail:
                    return (v,) + tail
        for start in nodes:
            order = path(start, nodes - {start})
            if order:
                assert len(order) == len(set(order)) == len(nodes)
                assert set(order) == nodes
                assert all(b in adj[a] for a, b in zip(order, order[1:]))
                return omitted, len(order)
    raise AssertionError('no spanning path')


if __name__ == '__main__':
    # Square pyramid, triangular bipyramid, and five parallel-sided rows
    # around a decagonal bipyramid's five alternating equatorial vertices.
    for neighbors in ([ [3,4,1], [0,4,2], [1,4,3], [2,4,0], [0,3,2,1] ],
                      [ [1,3,2,4], [2,3,0,4], [0,3,1,4], [0,1,2], [2,1,0] ]):
        print(replay([[tuple(sorted((i,j))) for j in row]
                      for i,row in enumerate(neighbors)]))
    print(replay([[((i-1)%5,1), ((i-1)%5,0), (i,0), (i,1)] for i in range(5)]))
