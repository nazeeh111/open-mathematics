"""Verify the probe identity with exact integer orientation tests."""

from itertools import combinations, permutations
from random import Random


def orientation(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def cycles(points):
    assert all(orientation(*triple) for triple in combinations(points, 3))

    def crosses(edge1, edge2):
        a, b = (points[i] for i in edge1)
        c, d = (points[i] for i in edge2)
        return (
            orientation(a, b, c) * orientation(a, b, d) < 0
            and orientation(c, d, a) * orientation(c, d, b) < 0
        )

    for tail in permutations(range(1, len(points))):
        if tail[0] > tail[-1]:
            continue
        cycle = (0,) + tail
        edges = list(zip(cycle, cycle[1:] + cycle[:1]))
        if not any(
            crosses(e, f) for e, f in combinations(edges, 2)
            if len(set(e + f)) == 4
        ):
            yield "".join(map(str, cycle))


square = [(0, 0), (6, 0), (6, 6), (0, 6)]
assert list(cycles(square)) == ["0123"]
assert list(cycles(square + [(3, 1)])) == ["01234", "01243", "01423", "03214"]
assert list(cycles(square + [(3, -1)])) == ["03214"]


def has_edge(cycle, u, v):
    return any({a, b} == {u, v} for a, b in zip(cycle, cycle[1:] + cycle[:1]))


def conditioned_count(cycles_on_side, original, sign):
    probe = str(len(original))
    count = 0
    for cycle in cycles_on_side:
        if has_edge(cycle, "0", "1"):
            i = cycle.index(probe)
            neighbors = (cycle[i - 1], cycle[(i + 1) % len(cycle)])
            off_line = [original[int(j)] for j in neighbors if j not in "01"]
            assert off_line
            count += all(sign * y > 0 for _, y in off_line)
    return count


def check_identity(original, plus, minus):
    flip_count = sum(
        orientation(a, b, plus) * orientation(a, b, minus) < 0
        for a, b in combinations(original, 2)
    )
    assert flip_count == 1
    cycles_plus = list(cycles(original + [plus]))
    cycles_minus = list(cycles(original + [minus]))
    e_plus = conditioned_count(cycles_plus, original, 1)
    e_minus = conditioned_count(cycles_minus, original, -1)
    assert len(cycles_plus) - len(cycles_minus) == e_plus - e_minus
    return len(cycles_plus), len(cycles_minus), e_plus, e_minus


assert check_identity(square, (3, 1), (3, -1)) == (4, 1, 3, 0)
deletion_example = [(-10, 0), (10, 0), (20, 30), (-40, 40), (50, 70), (-20, 30)]
check_identity(deletion_example, (0, 1), (0, -1))
assert "0145263" in cycles(deletion_example + [(0, 1)])
assert "014523" not in cycles(deletion_example)

nonhull_example = [(-1000, 0), (1000, 0), (-18000, 8000), (1000, -4000), (15000, -5000)]
assert check_identity(nonhull_example, (0, 1), (0, -1)) == (20, 24, 4, 8)

rng = Random(129)
tested = {"hull": 0, "nonhull": 0}
while sum(tested.values()) < 120:
    n = rng.randint(3, 6)
    original = [(-1, 0), (1, 0)] + [
        (rng.randint(-20, 20), rng.choice((-1, 1)) * rng.randint(1, 20))
        for _ in range(n - 2)
    ]
    if any(orientation(*triple) == 0 for triple in combinations(original, 3)):
        continue
    other_lines = list(combinations(original, 2))[1:]
    if any(orientation(a, b, (0, 0)) == 0 for a, b in other_lines):
        continue
    scaled = [(1000 * x, 1000 * y) for x, y in original]
    check_identity(scaled, (0, 1), (0, -1))
    both_sides = len({y > 0 for _, y in original[2:]}) > 1
    tested["nonhull" if both_sides else "hull"] += 1

assert all(tested.values())
print(f"Probe identity verified on {tested['hull']} hull and {tested['nonhull']} nonhull fixtures.")
