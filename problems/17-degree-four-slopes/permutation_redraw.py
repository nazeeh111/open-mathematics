#!/usr/bin/env python3
"""Exact sparse-permutation redraw with 12 regular-dodecagon slots."""
from collections import deque
from fractions import Fraction
from itertools import combinations, count
from math import lcm

import sys
sys.dont_write_bytecode = True
from port_chain import BLOCK_SIZE, READOUT, add, chain, det, proper, scale, subtract


TANGENT_SLOTS = {0: (3, 9), None: (5, 11), -1: (1, 7)}
TRACK_SLOTS = (0, 2, 4, 6)


def slot_assignments(length, permutation, centers):
    """Color readout tracks, then fill the unused slots in each block."""
    starts = set(range(-3, length))
    merged = {}
    for u, v in permutation.items():
        if u != v:
            assert u not in merged and v - 3 not in merged
            merged[u] = merged[v - 3] = u
    conflicts = {group: set() for group in merged.values()}
    for block in range(length):
        groups = [merged[block - j] for j in range(4) if block - j in merged]
        assert len(groups) == len(set(groups))
        for a, b in combinations(groups, 2):
            conflicts[a].add(b)
            conflicts[b].add(a)
    assert all(len(adjacent) <= 2 for adjacent in conflicts.values())
    families = {
        group: TANGENT_SLOTS[slope(subtract(centers[permutation[group]], centers[group]))]
        for group in conflicts
    }
    colors = {}
    for group in sorted(conflicts):
        if group in colors:
            continue
        colors[group] = families[group][0]
        queue = deque([group])
        while queue:
            u = queue.popleft()
            first, second = families[u]
            other = second if colors[u] == first else first
            for v in sorted(conflicts[u]):
                if families[v] != families[u]:
                    continue
                if v in colors:
                    assert colors[v] == other
                else:
                    colors[v] = other
                    queue.append(v)
    tracks = {start: colors[merged[start]] if start in merged else TRACK_SLOTS[start % 4]
              for start in starts}
    rows = []
    for block in range(length):
        readouts = [tracks[block - j] for j in range(4)]
        assert len(set(readouts)) == 4
        other = sorted(set(range(BLOCK_SIZE)) - set(readouts))
        rows.extend(other + readouts)
    return rows


def selected_points(permutation):
    points = {}
    match_edges = set()
    for root in sorted(permutation):
        if root in points:
            continue
        cycle = [root]
        while permutation[cycle[-1]] != root:
            cycle.append(permutation[cycle[-1]])
        left = 10 * len(points)
        if len(cycle) == 1:
            drawing = [(left, 0)]
        elif len(cycle) == 2:
            drawing = [(left, 0), (left + 3, 0)]
        else:
            drawing = [(left, 0), (left + 3, 0), (left, 3)]
            drawing += [(left, 3 - Fraction(3 * i, len(cycle) - 2)) for i in range(1, len(cycle) - 2)]
        points.update(zip(cycle, drawing))
        match_edges.update(tuple(sorted((u, permutation[u]))) for u in cycle if u != permutation[u])
    return points, sorted(match_edges)


def on_line(point, line):
    origin, direction = line
    return det(subtract(point, origin), direction) == 0


def interpolate(a, b, t):
    return add(a, scale(subtract(b, a), t))


def paths_through(points, match_edges, length):
    """Find two common slopes whose bends avoid all permutation edge lines."""
    vertices = sorted(points)
    gaps = list(zip(vertices, vertices[1:]))
    perm_lines = [(points[u], subtract(points[v], points[u])) for u, v in match_edges]
    pair_vectors = [subtract(q, p) for p, q in combinations(points.values(), 2)]
    for total in count(5):
        for t in range(2, total - 1):
            s = total - t
            if s == t:
                continue
            first, second = (1, t), (1, s)
            if not all(routing_direction(d) for d in (first, second)):
                continue
            if any(det(d, direction) == 0 for d in pair_vectors for direction in (first, second)):
                continue
            bends = {}
            for u, v in gaps:
                displacement = subtract(points[v], points[u])
                step = Fraction(det(displacement, second), det(first, second))
                bends[u, v] = add(points[u], scale(first, step))
            if any(on_line(p, line) for p in bends.values() for line in perm_lines):
                continue
            left = {u: (points[u], first) for u, _ in gaps}
            right = {v: (points[v], second) for _, v in gaps}
            if vertices[0] > 0:
                right[vertices[0]] = points[vertices[0]], second
            if vertices[-1] < length - 1:
                left[vertices[-1]] = points[vertices[-1]], first
            return bends, left, right, perm_lines


def open_segment_positions(a, b, amount, own, all_lines):
    if amount == 0:
        return []
    for denominator in count(amount + 1):
        choices = []
        for numerator in range(1, denominator):
            point = interpolate(a, b, Fraction(numerator, denominator))
            if not any(line != own and on_line(point, line) for line in all_lines):
                choices.append(point)
            if len(choices) == amount:
                return choices


def tail_positions(origin, direction, amount, own, all_lines):
    result = []
    if amount == 0:
        return result
    for i in count(1):
        p = add(origin, scale(direction, i))
        if not any(line != own and on_line(p, line) for line in all_lines):
            result.append(p)
        if len(result) == amount:
            return result


def quotient(length, permutation):
    points, matching = selected_points(permutation)
    path_edges = [(i, i + 1) for i in range(length - 1)]
    if not points:
        direction = next((1, t) for t in count(2) if routing_direction((1, t)))
        return [scale(direction, i) for i in range(length)], path_edges
    selected = sorted(points)
    bends, left, right, perm_lines = paths_through(points, matching, length)
    all_lines = [*left.values(), *right.values(), *perm_lines]
    for (u, v), bend in bends.items():
        inside = open_segment_positions(points[u], bend, v - u - 2, left[u], all_lines)
        points.update(zip(range(u + 1, v), (*inside, bend)))
    first, last = selected[0], selected[-1]
    if first:
        for i, p in enumerate(tail_positions(points[first], scale(right[first][1], -1), first,
                                             right[first], all_lines), 1):
            points[first - i] = p
    if last < length - 1:
        for i, p in enumerate(tail_positions(points[last], left[last][1], length - 1 - last,
                                             left[last], all_lines), 1):
            points[last + i] = p
    ordered = [points[i] for i in range(length)]
    edges = path_edges + matching
    assert proper(ordered, edges)
    return ordered, edges


def slope(d):
    return None if d[0] == 0 else Fraction(d[1], d[0])


ZERO = (0, 0)


def multiply(a, b):
    """Multiply elements a[0] + a[1]√3 and b[0] + b[1]√3."""
    return a[0] * b[0] + 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def sign(value):
    a, b = value
    if a >= 0 and b >= 0:
        return int(a != 0 or b != 0)
    if a <= 0 and b <= 0:
        return -1
    dominant = a if a * a > 3 * b * b else b
    return 1 if dominant > 0 else -1


def field_difference(p, q):
    return tuple(subtract(a, b) for a, b in zip(p, q))


def field_det(p, q):
    return subtract(multiply(p[0], q[1]), multiply(p[1], q[0]))


def distinct_directions(vectors):
    directions = []
    for vector in vectors:
        assert vector != (ZERO, ZERO)
        if all(field_det(vector, previous) != ZERO for previous in directions):
            directions.append(vector)
    return directions


def triangular_vector(vector):
    """Use the equilateral basis (2,0), (1,√3), keeping integer field coefficients."""
    x, y = vector
    return (2*x+y, 0), (0, y)


def dodecagon_slots():
    xs = ((2, 0), (0, 1), (1, 0), ZERO, (-1, 0), (0, -1),
          (-2, 0), (0, -1), (-1, 0), ZERO, (1, 0), (0, 1))
    ys = xs[9:] + xs[:9]
    return tuple(zip(xs, ys))


SLOTS = dodecagon_slots()
CHORD_DIRECTIONS = distinct_directions(field_difference(q, p) for p, q in combinations(SLOTS, 2))
assert len(CHORD_DIRECTIONS) == 12


def routing_direction(vector):
    euclidean = triangular_vector(vector)
    return all(field_det(euclidean, chord) != ZERO for chord in CHORD_DIRECTIONS)


def has_clear_slot(slot, direction):
    return all(i == slot or field_det(field_difference(p, SLOTS[slot]), direction) != ZERO
               for i, p in enumerate(SLOTS))


def verify_slot_geometry():
    for direction in ((1, 0), (0, 1), (-1, 1)):
        euclidean = triangular_vector(direction)
        assert not routing_direction(direction)
        slots = TANGENT_SLOTS[slope(direction)]
        assert set(slots) == {i for i in range(len(SLOTS)) if has_clear_slot(i, euclidean)}


def field_proper(points, edges):
    """Check properness with ordered integer pairs in Z[√3]."""
    if len(set(points)) != len(points):
        return False
    for u, v in edges:
        p, q = points[u], points[v]
        displacement = field_difference(q, p)
        axis = 0 if displacement[0] != ZERO else 1
        low, high = (p[axis], q[axis]) if sign(displacement[axis]) > 0 else (q[axis], p[axis])
        for w, r in enumerate(points):
            if w == u or w == v:
                continue
            coordinate = r[axis]
            if sign(subtract(coordinate, low)) <= 0 or sign(subtract(high, coordinate)) <= 0:
                continue
            if field_det(displacement, field_difference(r, p)) == ZERO:
                return False
    return True


def redraw(length, permutation):
    """Return (scaled Z[√3] points, edges, slope count, dyadic scale exponent)."""
    if length < 1 or set(permutation) != set(permutation.values()):
        raise ValueError("Provide a permutation of a subset of a nonempty chain")
    keys = sorted(permutation)
    if keys and (keys[0] < 0 or keys[-1] >= length or any(b - a < 7 for a, b in zip(keys, keys[1:]))):
        raise ValueError("Selected block indices must be at least seven apart")
    centers, quotient_edges = quotient(length, permutation)
    labels = slot_assignments(length, permutation, centers)
    quotient_directions = distinct_directions(
        triangular_vector(subtract(centers[v], centers[u])) for u, v in quotient_edges
    )
    assert len(quotient_directions) <= 5
    extra_directions = [d for d in quotient_directions
                        if all(field_det(d, chord) != ZERO for chord in CHORD_DIRECTIONS)]
    assert len(extra_directions) <= 2

    _, edges = chain(length)
    edges += [(BLOCK_SIZE*u + READOUT, BLOCK_SIZE*v + READOUT + 3) for u, v in permutation.items()]
    for u, v in edges:
        if u // BLOCK_SIZE != v // BLOCK_SIZE:
            assert labels[u] == labels[v]
            direction = triangular_vector(subtract(centers[v // BLOCK_SIZE], centers[u // BLOCK_SIZE]))
            assert has_clear_slot(labels[u], direction)
    denominator = lcm(*(Fraction(c).denominator for center in centers for c in center))
    integral_centers = [triangular_vector(tuple(int(denominator * c) for c in center))
                        for center in centers]

    # Nonincident centers have positive distance from each quotient segment.
    # At incident centers the slot chords avoid the edge direction, so halving
    # eventually gives a proper drawing. Scaling the result as a whole keeps
    # field coordinates integral without changing collinearity or directions.
    for exponent in count(1):
        dilation = 2**exponent
        points = [
            tuple(add(scale(c, dilation), scale(slot, denominator))
                  for c, slot in zip(integral_centers[i // BLOCK_SIZE], SLOTS[label]))
            for i, label in enumerate(labels)
        ]
        if field_proper(points, edges):
            break
    for u, v in edges:
        if u // BLOCK_SIZE != v // BLOCK_SIZE:
            displacement = field_difference(integral_centers[v // BLOCK_SIZE], integral_centers[u // BLOCK_SIZE])
            assert field_difference(points[v], points[u]) == tuple(scale(c, dilation) for c in displacement)
    palette = distinct_directions(field_difference(points[v], points[u]) for u, v in edges)
    assert len(palette) <= 14
    return points, edges, len(palette), exponent


if __name__ == "__main__":
    verify_slot_geometry()
    cases = (
        (1, {}),
        (8, {0: 7, 7: 0}),
        (16, {0: 7, 7: 14, 14: 0}),
        (30, {1: 8, 8: 1, 15: 15, 22: 29, 29: 22}),
        (33, {2: 9, 9: 16, 16: 23, 23: 30, 30: 2}),
    )
    for length, permutation in cases:
        points, edges, slopes, exponent = redraw(length, permutation)
        print(f"{length} blocks, {len(permutation)} permutation edges: {len(points)} vertices, "
              f"{len(edges)} edges, {slopes} slopes, scale 2^-{exponent}")
