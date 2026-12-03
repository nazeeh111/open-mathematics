"""Verify the seven-vertex pentagon-palette classification."""
from itertools import combinations
from maximal_deficient import representatives as deficient
from small_quartic_graphs import representatives as quartic
from search import between, find_drawing, has_palette_slope


def search(edges, order):
    adjacency = {v:set() for v in order}
    for u,v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    points, _ = find_drawing(adjacency, order)
    return points


def main():
    graphs = [set(g['edges']) for g in quartic(7)[0]+deficient(7)[0]]
    assert len(graphs)==9
    cross = {(min(i,j),max(i,j)) for i in (0,1,5,6) for j in (2,3,4)}
    assert graphs[0] == cross | {(0,1),(5,6)}
    assert search(graphs[0]-{(5,6)}, range(7)) is None
    points = [((0,0),(0,0)), ((1,0),(0,0)), ((-1,-3),(2,3)),
              ((0,-1),(0,1)), ((0,0),(0,1)), ((-1,-2),(1,2)), ((-1,-2),(1,3))]
    assert len(set(points)) == 7
    for u,v in graphs[0]-{(0,2)}:
        assert has_palette_slope(points[u], points[v])
        assert all(not between(points[u],points[v],p)
                   for w,p in enumerate(points) if w not in (u,v))
    for i, extra, order in [
        (1, None, range(7)), (2, None, [1,3,4,5,6,2,0]),
        (3, (1,2), range(7)), (6, (2,4), [0,1,2,4,5,3,6]),
        (7, None, [0,2,3,6,4,5,1]), (8, (1,2), [0,1,2,4,5,3,6])]:
        assert search(graphs[i] | ({extra} if extra else set()), order) is not None
    assert {e for e in graphs[4] if 0 in e} == {(0,1)}
    assert sum(1 in e for e in graphs[4]) == 3
    assert graphs[5] == (set(combinations(range(2,7),2))-{(2,3)}) | {(0,2),(0,1),(1,3)}
    print('Verified the seven-vertex catalogue, the punctured obstruction and the cross-edge deletion.')


if __name__=='__main__':
    main()
