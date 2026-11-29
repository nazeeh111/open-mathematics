"""Test the two-sided triangulation certificate on complete boundary words."""
from itertools import combinations, pairwise, permutations
from random import Random

from count import count_by_permutations, crosses, orientation
from near_hull import boundary_and_interior
from verify_algebraic import turning_number
from verify_spoke_dp import count_notches, incircle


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


if __name__ == '__main__':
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
