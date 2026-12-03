"""Replay the order-six maximal graphs in the regular pentagon palette."""
from itertools import combinations
from maximal_deficient import representatives as deficient
from small_quartic_graphs import representatives as quartic
from search import has_palette_slope, between

# Coordinate (a,b) represents a+b*phi. Entries follow vertex order.
A = ((0,0),(0,0))
B = ((1,0),(0,0))
C = ((0,-1),(0,1))
fixtures = [
    [A, ((0,-2),(2,2)), B, C, ((0,-2),(1,2)), ((0,-1),(1,2))],
    [A, B, C, ((0,0),(0,1)), ((-1,0),(0,1)), ((0,-1),(1,1))],
]


def main():
    first, second = deficient(6)[0]
    octahedron, = quartic(6)[0]
    # Suppressing vertex 0 in the first graph recovers the complete graph.
    restored = {tuple(e) for e in first['edges'] if 0 not in e} | {(1, 2)}
    assert restored == set(combinations(range(1, 6), 2))
    assert {tuple(e) for e in first['edges'] if 0 in e} == {(0, 1), (0, 2)}
    for points, graph in zip(fixtures, [second, octahedron]):
        assert len(set(points)) == 6
        for u, v in graph['edges']:
            assert has_palette_slope(points[u], points[v])
            assert all(not between(points[u], points[v], p)
                       for w, p in enumerate(points) if w not in (u, v))
    print('All three maximal connected order-six cases accept the pentagon palette.')


if __name__ == '__main__':
    main()
