"""Check reflected count parity and a three-copy rotational counterexample."""
from itertools import combinations, pairwise, permutations
from count import contains_other_point, count_by_residual_conflicts, is_simple, orientation


def prescribed(points):
    banned = {e for e in combinations(range(len(points)), 2) if contains_other_point(points, e)}
    # Root at 0 and traverse required edge 01 first, fixing the direction.
    paths = ((0, 1) + tail + (0,) for tail in permutations(range(2, len(points))))
    return sum(is_simple(points, path) and
               not any(tuple(sorted(e)) in banned for e in pairwise(path)) for path in paths)


def rotation(point):
    x, y = point
    return -y, x - y


if __name__ == '__main__':
    ports = ((0, 0), (5, 0))
    sample = ((0, 1), (1, 3), (2, 1), (3, 2), (4, 1), (6, 3))
    cases = 0
    for size in (1, 2, 3):
        for upper in combinations(sample, size):
            original = ports + upper
            double = original + tuple((x,-y) for x,y in upper)
            assert count_by_residual_conflicts(double) % 2 == prescribed(original) % 2
            cases += 1
    base = ((101,1), (101,3), (100,3))
    points = base + tuple(map(rotation, base)) + tuple(rotation(rotation(p)) for p in base)
    assert all(orientation(*triple) for triple in combinations(points, 3))
    cycle = (0,8,1,3,2,4,6,5,7)
    assert tuple((i+3) % 9 for i in cycle) == cycle[3:] + cycle[:3]
    assert is_simple(points, cycle + cycle[:1])
    assert all(a//3 != b//3 for a,b in pairwise(cycle + cycle[:1]))
    print(f'{cases} reflection parity checks; a general-position integer orbit with nine inter-copy edges.')
