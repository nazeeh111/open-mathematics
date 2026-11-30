"""Enumerate direct joins of the width-eleven four-bit register modules.

A seam bit is one when its left cell is below its right cell. Each relation
row is a bitmask of output states. The first register feature is the low bit.
"""

from itertools import product
from time import perf_counter

from register_four_distance import HALF, find_stack, local_states
from strip_join import hinges


WIDTH = 2 * HALF


def transform(order, offset, flags):
    flip_rows, flip_columns, invert_ranks = (bool(flags & mask) for mask in (1, 2, 4))
    result = []
    for cell in reversed(order) if invert_ranks else order:
        row, column = divmod(cell, HALF)
        if flip_rows:
            row = 2 - row
        if flip_columns:
            column = HALF - 1 - column
        result.append(row * WIDTH + offset + column)
    return tuple(result)


def code(bits):
    return sum(int(bit) << i for i, bit in enumerate(bits))


def join(ls, rs, incident, edges, first):
    rank = {cell: index for _, order in (ls[0], rs[0]) for index, cell in enumerate(order)}
    seam = [first]
    # At each interface vertex, the four comparison bits have odd parity.
    # The checkerboard corrections to mountain/valley bits cancel.
    for row in range(2):
        a = row * WIDTH + HALF - 1
        b = a + 1
        seam.append(1 ^ seam[-1] ^ (rank[a] < rank[a + WIDTH]) ^ (rank[b] < rank[b + WIDTH]))

    predecessors = [[] for _ in incident]
    for a, b, side in edges:
        if side < 2 and a % WIDTH == HALF - 1:
            forward = seam[a // WIDTH]
        else:
            forward = rank[a] < rank[b]
        earlier, later = (a, b) if forward else (b, a)
        predecessors[later].append(earlier)

    relation = set()
    order_pairs = 0
    for (left_state, left), (right_state, right) in product(ls, rs):
        if find_stack((left, right, ()), predecessors, incident) is not None:
            relation.add((left_state, right_state))
            order_pairs += 1
    return tuple(seam), relation, order_pairs


def expected(left, right, first):
    if (left, right) == (0, 2):
        return {(state, state) for state in range(16)}, 72
    if (left, right) != (2, 0):
        return set(), 0

    # Low two bits form a diamond; the two high bits are preserved.
    low_relation = ((0,), (0, 1, 2, 3), (0, 2), (0, 3))
    pairs = {(state, (state & 12) | low)
             for state in range(16) for low in low_relation[state & 3]}
    return ({(b, a) for a, b in pairs} if first else pairs), 81


def main():
    start = perf_counter()
    edges = list(hinges(3, WIDTH))
    incident = [[] for _ in range(3 * WIDTH)]
    for a, b, side in edges:
        incident[a].append((b, side))
        incident[b].append((a, side))

    states = local_states()
    # A global row reflection and rank reversal normalize the left transform
    # to unchanged or column-reflected, without swapping the two modules.
    nonempty = 0
    for left, right in product((0, 2), range(8)):
        ls = [(code(bits), transform(order, 0, left)) for bits, order in states]
        rs = [(code(bits), transform(order, HALF, right)) for bits, order in states]
        for first in (0, 1):
            seam, relation, count = join(ls, rs, incident, edges, first)
            assert (relation, count) == expected(left, right, first)
            if not relation:
                continue
            nonempty += 1
            assert seam[0] == seam[2] != seam[1]
            assert all((state, state) in relation for state in range(16))
            print(f"left {left}, right {right}, seam {seam}: {count} compatible order pairs")
            print([sum(1 << output for source, output in relation if source == state)
                   for state in range(16)], flush=True)

    assert nonempty == 4
    print(f"32 normalized joins, 4 nonempty; {perf_counter() - start:.2f} seconds")


if __name__ == "__main__":
    main()
