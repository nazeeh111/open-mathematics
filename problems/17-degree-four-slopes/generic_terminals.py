#!/usr/bin/env python3
"""Compare exact terminal-motion ranks for two placements of a port chain."""

from fractions import Fraction
from itertools import product

from port_chain import BLOCK_SIZE, READOUT, STEP, add, block, chain, proper, rank, subtract


def direction_rows(points, edges):
    """Encode parallel motion along the original direction of each edge."""
    rows = []
    for u, v in edges:
        dx, dy = subtract(points[v], points[u])
        rows.append({2 * u: -dy, 2 * u + 1: dx, 2 * v: dy, 2 * v + 1: -dx})
    return rows


def terminal_pins(order):
    terminals = (v for v in range(order) if v % BLOCK_SIZE >= READOUT)
    return [{2 * v + axis: 1} for v in terminals for axis in (0, 1)]


def motion_dimensions(points, edges):
    assert proper(points, edges)
    rows = direction_rows(points, edges)
    free_rank = rank(rows)
    pinned_rank = rank(rows + terminal_pins(len(points)))
    # The restricted motion-to-terminals map has kernel precisely the
    # motions that satisfy both the original equations and the pins.
    image_dimension = pinned_rank - free_rank
    pinned_nullity = 2 * len(points) - pinned_rank
    return free_rank, image_dimension, pinned_nullity


def parabola_points(order):
    # Every nonvertical line meets the parabola at most twice, and every
    # vertical line meets it once.
    return tuple((i, i * i) for i in range(order))


def verify_parabola_blocks():
    """Check the two local ranks that extend to chains of every length."""
    _, edges = chain(1)
    rows = direction_rows(parabola_points(BLOCK_SIZE), edges)
    assert rank(rows + terminal_pins(BLOCK_SIZE)) == 2 * BLOCK_SIZE

    _, edges = chain(2)
    last_block_edges = [(u, v) for u, v in edges if max(u, v) >= BLOCK_SIZE]
    last_block_rows = direction_rows(parabola_points(2 * BLOCK_SIZE), last_block_edges)
    restricted = [{i: value for i, value in row.items() if i >= 2 * BLOCK_SIZE}
                  for row in last_block_rows]
    assert len(restricted) == rank(restricted) == 23
    # Shifting the index by h acts on (x,y) via (x+h,y+2hx+h²).
    # The first rank therefore kills any motion with all terminals pinned,
    # block by block. The second gives independence of all edge rows by
    # restricting a putative dependence to the last block and repeating.
    print("Parabola local ranks: 24 on the pinned block, 23 on the restricted last block")


def directions(points, edges):
    palette = set()
    for u, v in edges:
        dx, dy = subtract(points[v], points[u])
        palette.add(Fraction(dy, dx) if dx else None)
    return palette


def verify_swapped_blocks():
    original, local_edges = block()
    swapped = list(original)
    swapped[2], swapped[3] = swapped[3], swapped[2]
    assert motion_dimensions(original, local_edges) == (20, 3, 1)
    assert motion_dimensions(swapped, local_edges) == (20, 4, 0)
    positions, edges = chain(2)
    base_palette = directions(positions, edges)
    palette = set(base_palette)
    last_edges = [(u, v) for u, v in edges if max(u, v) >= BLOCK_SIZE]
    for left, right in product((original, swapped), repeat=2):
        points = tuple(left) + tuple(add(STEP, p) for p in right)
        assert proper(points, edges)
        palette.update(directions(points, edges))
        rows = direction_rows(points, last_edges)
        restricted = [{i: value for i, value in row.items() if i >= 2 * BLOCK_SIZE}
                      for row in rows]
        assert len(restricted) == rank(restricted) == 23
    assert len(base_palette) == 15
    assert palette - base_palette == {Fraction(1), Fraction(4, 3)}
    print("Swapping vertices 2 and 3: pinned nullities 1 and 0, "
          "four restricted ranks 23, common palette of 17 slopes")


def verify(length):
    original, edges = chain(length)
    order = len(original)
    parabola = parabola_points(order)

    degrees = [0] * order
    for u, v in edges:
        degrees[u] += 1
        degrees[v] += 1
    assert max(degrees) == 4
    assert len(edges) == 23 * length - 3
    deficiency = sum(4 - d for d in degrees)
    assert deficiency == 2 * length + 6

    original_result = motion_dimensions(original, edges)
    parabola_result = motion_dimensions(parabola, edges)
    assert original_result == (len(edges), 3, length)
    assert parabola_result == (len(edges), length + 3, 0)
    print(f"{length} blocks: deficiency {deficiency}, direction rank {len(edges)}, "
          f"terminal dimension {original_result[1]} (original), {parabola_result[1]} (parabola)")


if __name__ == "__main__":
    verify_parabola_blocks()
    verify_swapped_blocks()
    for length in (1, 2, 3, 4, 6):
        verify(length)
