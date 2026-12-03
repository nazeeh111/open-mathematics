"""Construct and verify the four-slope drawing at truncation degree four."""
from collections import Counter
from fractions import Fraction
from math import lcm
from random import Random

from truncated_quadratic import right_step


DIRECTIONS = ((1, 0), (0, 1), (1, 1), (1, -1))
BASE_MASK = (1 << 14) - 1


def cubic_fibers():
    representatives = [0]
    index = {0: 0}
    transitions = []
    for i, g in enumerate(representatives):
        for letter in (0, 1):
            neighbor = right_step(g, letter, 4)
            base = neighbor & BASE_MASK
            if base not in index:
                index[base] = len(representatives)
                representatives.append(neighbor)
            j = index[base]
            shift = neighbor ^ representatives[j]
            color = 2*letter + ((g >> letter) & 1)
            transitions.append((i, j, shift, color))
    labels = {0: 0}
    for _, _, shift, _ in transitions:
        if shift not in labels:
            bit = len(labels)
            labels.update({h ^ shift: code ^ bit for h, code in list(labels.items())})
    assert len(representatives) == 128 and len(labels) == 64
    assert all(h & BASE_MASK == 0 for h in labels)
    return representatives, labels, transitions


def sign(character, code):
    return -1 if (character & code).bit_count() % 2 else 1


def mode(character, labels, transitions, rng, directions=DIRECTIONS):
    # Sparse rational elimination, one planar point per base vertex.
    pivots = {}
    for i, j, shift, color in transitions:
        dx, dy = directions[color]
        parity = sign(character, labels[shift])
        row = {2*i: -dy, 2*i+1: dx, 2*j: parity*dy, 2*j+1: -parity*dx}
        while True:
            row = {t: Fraction(a) for t, a in row.items() if a}
            if not row:
                break
            pivot = min(row)
            value = row[pivot]
            if pivot not in pivots:
                pivots[pivot] = {t: a/value for t, a in row.items()}
                break
            for t, a in pivots[pivot].items():
                row[t] = row.get(t, 0) - value*a
    values = [Fraction(rng.randrange(1, 10**17)) for _ in range(256)]
    for pivot, row in sorted(pivots.items(), reverse=True):
        values[pivot] = -sum(a*values[t] for t, a in row.items() if t != pivot)
    return values, 256-len(pivots)


def verify_normal_separation(modes, base_order):
    """Check the character-span condition at every base vertex and edge color."""
    for i in range(base_order):
        for dx, dy in DIRECTIONS:
            span = {0}
            for character, v in enumerate(modes):
                if dx*v[2*i+1] != dy*v[2*i]:
                    span.update([code ^ character for code in span])
            assert len(span) == len(modes)
    common = [c for c, v in enumerate(modes) if c and all(
        dx*v[2*i+1] != dy*v[2*i] for i in range(base_order) for dx, dy in DIRECTIONS)]
    basis = []
    span = {0}
    for c in common:
        if c not in span:
            basis.append(c)
            span.update([code ^ c for code in span])
    assert len(basis) == 6 and len(span) == len(modes)
    return basis


def drawing():
    reps, labels, transitions = cubic_fibers()
    rng = Random(11)
    modes = [mode(c, labels, transitions, rng)[0] for c in range(64)]
    verify_normal_separation(modes, len(reps))
    denominator = lcm(*(a.denominator for v in modes for a in v))
    modes = [[int(a*denominator) for a in v] for v in modes]
    points = {}
    for i, g in enumerate(reps):
        for shift, code in labels.items():
            points[g ^ shift] = tuple(
                sum(sign(c, code)*v[2*i+axis] for c, v in enumerate(modes))
                for axis in (0, 1))
    return points


def verify(points):
    reachable = {0}
    queue = [0]
    edges = set()
    for g in queue:
        for letter in (0, 1):
            h = right_step(g, letter, 4)
            if h not in reachable:
                reachable.add(h)
                queue.append(h)
            edges.add(tuple(sorted((g, h))))
            dx, dy = DIRECTIONS[2*letter + ((g >> letter) & 1)]
            x, y = points[g]
            u, v = points[h]
            assert dx*(v-y) == dy*(u-x)
    assert reachable == points.keys() and len(edges) == 16384
    assert len(set(points.values())) == len(points) == 8192
    for dx, dy in DIRECTIONS:
        lines = Counter(dx*y-dy*x for x, y in points.values())
        assert len(lines) == 4096 and set(lines.values()) == {2}


if __name__ == '__main__':
    verify(drawing())
    print("Verified 8192 vertices, 16384 edges, and two vertices per occupied line.")
