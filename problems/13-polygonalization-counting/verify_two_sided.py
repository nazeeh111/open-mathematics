"""Test the two-sided triangulation certificate on complete boundary words."""
from itertools import combinations, pairwise, permutations
from random import Random

from count import count_by_permutations, crosses, orientation
from near_hull import boundary_and_interior
from verify_algebraic import turning_number
from verify_spoke_dp import count_notches, incircle, locally_delaunay


def parses(points, order):
    word = tuple(points[i] for i in order)
    return count_notches(word, [None]*len(word), [], 0).get(0, 0)


def counts(points):
    boundary, _ = boundary_and_interior(points)
    hull = tuple(points.index(p) for p in boundary)
    inside_only = joint = 0
    for tail in permutations(i for i in range(len(points)) if i != hull[0]):
        order = (hull[0],) + tail
        if tuple(x for x in order if x in hull) != hull:
            continue
        main = parses(points, order)
        inside_only += main
        if not main:
            continue
        closed = order + order[:1]
        start = 0
        for end in range(1, len(closed)):
            if closed[end] not in hull:
                continue
            if end > start+1:
                pocket = (closed[start],) + tuple(reversed(closed[start+1:end+1]))
                main *= parses(points, pocket)
            start = end
        joint += main
    return inside_only, joint


def empty_triangle_witness():
    points = ((3,183),(114,68),(87,90),(77,130),(147,61),(118,9),(65,198),(27,163))
    word = (0,5,2,4,7,3,1,6)
    triangles = ((0,7,6),(0,5,7),(5,2,7),(2,4,7),(7,3,6),(3,1,6))
    edges = list(pairwise(word + word[:1]))
    assert tuple(points.index(v) for v in boundary_and_interior(points)[0]) == (0,5,4,6)
    assert all(orientation(*t) for t in combinations(points,3))
    assert all(incircle(*t) for t in combinations(points,4))
    assert turning_number(points, edges) == 1
    assert sum(crosses(points,e,f) for e,f in combinations(edges,2)) == 4

    def check_parse(order, faces, outside=None):
        if len(order) == 2:
            assert not faces
            return
        a, b = order[0], order[-1]
        root, *remaining = faces
        u, k, v = root
        assert (a,b) == (u,v)
        oriented_edges = tuple(pairwise(root + root[:1]))
        assert orientation(*(points[z] for z in root)) > 0
        assert not any(all(orientation(points[i],points[j],x)>0 for i,j in oriented_edges)
                       for x in points)
        if outside is not None:
            assert locally_delaunay(points[a],points[b],points[outside],points[k])
        split = order.index(k)
        assert 0 < split < len(order)-1
        check_parse(order[:split+1], remaining[:split-1], b)
        check_parse(order[split:], remaining[split-1:], a)

    check_parse(word, triangles)
    print("Eight-point fixture: six empty positive triangles, four boundary crossings.")


if __name__ == '__main__':
    empty_triangle_witness()
    points = ((24,21),(37,27),(18,16),(48,46),(39,6),(38,29))
    order = (2,5,1,0,4,3)
    edges = list(pairwise(order + order[:1]))
    assert turning_number(points, edges) == 1
    assert sum(crosses(points,a,b) for a,b in combinations(edges,2)) == 2
    assert parses(points, order) == 1 and parses(points, (2,4,0,1,5)) == 0
    simple = count_by_permutations(points)
    one, both = counts(points)
    assert both == simple < one
    print(f'Six-point fixture: interior-only parses {one}, joint parses {both}, simple cycles {simple}.')
    rng = Random(16)
    for n in range(4,9):
        for _ in range(6):
            while True:
                points = tuple(zip(rng.sample(range(100),n), rng.sample(range(100),n)))
                if (all(orientation(*s) for s in combinations(points,3))
                        and all(incircle(*s) for s in combinations(points,4))):
                    break
            assert counts(points)[1] == count_by_permutations(points)
    print('Joint parse count agrees with exhaustive cycle counts on 30 further point sets.')
