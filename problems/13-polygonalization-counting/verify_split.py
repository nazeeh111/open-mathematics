"""Check hull-vertex splitting by contracting every adjacent-twin cycle."""
from itertools import combinations, permutations
from count import orientation, is_simple


def cycles(points):
    assert all(orientation(*triple) for triple in combinations(points, 3))
    for tail in permutations(range(1, len(points))):
        if tail[0] < tail[-1] and is_simple(points, (0,) + tail + (0,)):
            yield (0,) + tail


def check(points):
    # Split vertex 0 horizontally; all other input vertices have positive y.
    assert points[0] == (0, 0) and all(y > 0 for _, y in points[1:])
    scale = 2 + 2 * max(y for _, y in points)
    twin = len(points)
    split = [(-1, 0)] + [(scale*x, scale*y) for x, y in points[1:]] + [(1, 0)]
    base = set(cycles(points))
    lifts = []
    other = 0
    for cycle in cycles(split):
        if twin in (cycle[1], cycle[-1]):
            tail = tuple(v for v in cycle[1:] if v != twin)
            lifts.append((0,) + min(tail, tail[::-1]))
        else:
            other += 1
    assert len(lifts) == len(base) and set(lifts) == base
    return len(base), other


if __name__ == "__main__":
    from random import Random
    rng = Random(16)
    checked = 0
    for n in range(3, 8):
        for _ in range(12):
            while True:
                points = [(0, 0)] + rng.sample([(x,y) for x in range(-9,10)
                                                for y in range(1,12)], n-1)
                if all(orientation(*triple) for triple in combinations(points, 3)):
                    break
            check(points)
            checked += 1
    print(f"Verified bijections on {checked} general-position inputs.")
