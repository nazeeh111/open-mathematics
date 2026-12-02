#!/usr/bin/env python3
"""Exact synchronized cover of the four-cube and the modulus-three Apollonian graph."""
from collections import Counter
from itertools import permutations
import sys

sys.dont_write_bytecode = True
from apollonian_slopes import DIRECTIONS, cayley_graph, draw, girth, normal, verify_drawing


def cube_points():
    points = []
    for bits in range(16):
        point = tuple(sum((4**i) * direction[axis] for i, direction in enumerate(DIRECTIONS)
                          if bits & (1 << i)) for axis in range(2))
        points.append(point)
    return points


def joined_orbit(cayley):
    states = [(0, 0)]
    index = {states[0]: 0}
    adjacency = []
    for bits, matrix in states:
        neighbors = []
        for i, step in enumerate(cayley[matrix]):
            state = bits ^ (1 << i), step
            if state not in index:
                index[state] = len(states)
                states.append(state)
            neighbors.append(index[state])
        adjacency.append(tuple(neighbors))
    return states, adjacency


def antipodal(bits):
    return min(bits, bits ^ 15)


def determinant(matrix):
    total = 0
    for perm in permutations(range(4)):
        inversions = sum(perm[i] > perm[j] for i in range(4) for j in range(i + 1, 4))
        a, b, c, d = (matrix[i][perm[i]] for i in range(4))
        total += (-1)**inversions * a * b * c * d
    return total


def verify_cover(states, adjacency, cayley, matrices, prime):
    signs = [determinant(matrix) % prime for matrix in matrices]
    assert set(signs) == {1, prime - 1}
    compatible = {(bits, m) for bits in range(16) for m, sign in enumerate(signs)
                  if bin(bits).count("1") % 2 == (sign == prime - 1)}
    assert set(states) == compatible
    cube_fibers = Counter(bits for bits, _ in states)
    antipodal_fibers = Counter(antipodal(bits) for bits, _ in states)
    matrix_fibers = Counter(matrix for _, matrix in states)
    assert len(cube_fibers) == 16 and len(set(cube_fibers.values())) == 1
    assert len(antipodal_fibers) == 8 and len(set(antipodal_fibers.values())) == 1
    assert len(matrix_fibers) == len(cayley) and len(set(matrix_fibers.values())) == 1
    for vertex, (bits, matrix) in enumerate(states):
        neighbors = adjacency[vertex]
        assert len(set(neighbors)) == 4 and vertex not in neighbors
        expected_quotient = {antipodal(other) for other in range(16)
                             if bin(other).count("1") % 2 != bin(bits).count("1") % 2}
        assert len(expected_quotient) == 4
        assert {antipodal(states[v][0]) for v in neighbors} == expected_quotient
        for i, v in enumerate(neighbors):
            assert adjacency[v][i] == vertex
            assert states[v] == (bits ^ (1 << i), cayley[matrix][i])
    return cube_fibers[0], antipodal_fibers[0], matrix_fibers[0]


def joined_points(states, matrices):
    """Choose a scale that makes equality in each coordinate test factorwise."""
    cube = cube_points()
    matrix_points, _ = draw(matrices)
    projected_values = [[point[axis] for point in cube] for axis in range(2)]
    projected_values += [[normal(point, direction) for point in cube] for direction in DIRECTIONS]
    scale = 1 + max(max(values) - min(values) for values in projected_values)
    points = [
        (cube[bits][0] + scale * matrix_points[matrix][0],
         cube[bits][1] + scale * matrix_points[matrix][1])
        for bits, matrix in states
    ]
    return points, scale


def verify_geometry(states, adjacency, matrices, cayley):
    verify_drawing(matrices, cayley)
    points, scale = joined_points(states, matrices)
    assert len(set(points)) == len(states)
    # Each factor has two choices on a given edge line. Flipping a generator
    # changes parity in both factors, so the mixed choices leave the orbit.
    for i, direction in enumerate(DIRECTIONS):
        values = [normal(point, direction) for point in points]
        sizes = Counter(values)
        assert set(sizes.values()) == {2}
        assert all(values[u] == values[neighbors[i]] for u, neighbors in enumerate(adjacency))
    return scale


def main():
    prime = 3
    matrices, cayley = cayley_graph(prime)
    states, adjacency = joined_orbit(cayley)
    fibers = verify_cover(states, adjacency, cayley, matrices, prime)
    scale = verify_geometry(states, adjacency, matrices, cayley)
    # The synchronized orbit is itself a Cayley graph, so a single BFS root suffices.
    matrix_girth, joined_girth = girth(cayley), girth(adjacency)
    assert joined_girth >= max(4, matrix_girth)
    print(f"Joined cover: {len(states)} vertices, {2 * len(states)} edges, girth {joined_girth}")
    print(f"Fiber sizes over Q4, K4,4 and Apollonian factors: {fibers}")
    print(f"Apollonian girth {matrix_girth}; four exact slopes, scale {scale}")


if __name__ == "__main__":
    main()
