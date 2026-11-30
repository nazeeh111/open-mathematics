"""Verify the four-bit distance register by exact three-chain search."""

import argparse
from itertools import product
from time import perf_counter

from mirror_shell import FIXTURES, exact_orders, mirror
from register_copy import layer_directions
from register_distance import verify_witness
from strip_join import hinges


FIXTURE = FIXTURES[-1]
HALF = FIXTURE.width // 2
BASE = 2
CUTOFF = 204


def grid(spacers):
    """Retain both shells and replace their central join by the rebound band."""
    if spacers < 2 or spacers % 2:
        raise ValueError("the spacer count must be even and at least two")
    width = FIXTURE.width + spacers
    directions = {}

    def add(a, b):
        edge = min(a, b), max(a, b)
        assert edge not in directions
        directions[edge] = a < b

    def shift(cell):
        row, column = divmod(cell, FIXTURE.width)
        return row * width + column + spacers * (column >= HALF)

    for a, b in layer_directions(FIXTURE.width, FIXTURE.labels):
        if (a % FIXTURE.width < HALF) == (b % FIXTURE.width < HALF):
            add(shift(a), shift(b))
    for row in range(3):
        for column in range(HALF - 1, HALF + spacers):
            a = row * width + column
            b = a + 1
            forward = (row == 1) != (column == HALF + spacers - 1)
            if forward:
                add(a, b)
            else:
                add(b, a)
        if row < 2:
            for column in range(HALF, HALF + spacers):
                a = row * width + column
                add(a + width, a)

    edges = list(hinges(3, width))
    assert len(edges) == 5 * width - 3
    assert directions.keys() == {(a, b) for a, b, _ in edges}
    labels = "".join(str(int(not directions[a, b]) ^ (sum(divmod(a, width)) % 2))
                     for a, b, _ in edges)
    return width, edges, labels


def local_states():
    """Enumerate the complete width-eleven left half. The right half is its mirror."""
    def local(cell):
        row, column = divmod(cell, FIXTURE.width)
        return row * HALF + column

    arrows = {}
    left, right = set(), set()
    for a, b in layer_directions(FIXTURE.width, FIXTURE.labels):
        if a % FIXTURE.width < HALF and b % FIXTURE.width < HALF:
            left.add((a, b))
            u, v = local(a), local(b)
            arrows[min(u, v), max(u, v)] = u < v
        elif a % FIXTURE.width >= HALF and b % FIXTURE.width >= HALF:
            right.add((a, b))
    assert right == {(mirror(FIXTURE.width, a), mirror(FIXTURE.width, b)) for a, b in left}

    labels = "".join(str(int(not arrows[a, b]) ^ (sum(divmod(a, HALF)) % 2))
                     for a, b, _ in hinges(3, HALF))
    features = [(local(a), local(b)) for a, b in FIXTURE.features]
    states = [
        (tuple(rank[a] < rank[b] for a, b in features),
         tuple(sorted(range(3 * HALF), key=rank.__getitem__)))
        for rank in exact_orders(HALF, labels)
    ]
    assert len(states) == 36
    assert len({state for state, _ in states}) == 16
    # A5 < B10 reads the conjunction of the first two bits.
    for bits, order in states:
        assert (order.index(5) < order.index(21)) == (bits[0] and bits[1])
    return states


def center_chain(width, arrows):
    """Verify that the directed grid forces a total order of the spacer cells."""
    columns = range(HALF, width - HALF)
    chain = (tuple(2 * width + c for c in reversed(columns))
             + tuple(width + c for c in columns)
             + tuple(reversed(columns)))
    forward = [[] for _ in range(3 * width)]
    for a, b in arrows:
        forward[a].append(b)
    for a, b in zip(chain, chain[1:]):
        pending = [a]
        visited = {a}
        while pending and b not in visited:
            for cell in forward[pending.pop()]:
                if cell not in visited:
                    visited.add(cell)
                    pending.append(cell)
        assert b in visited, (a, b)
    return chain


def demands(chains, predecessors, membership, position):
    """For each cell, compute the required prefix length in all three chains."""
    size = len(predecessors)
    needed = [[0, 0, 0] for _ in predecessors]
    used = [0, 0, 0]
    for _ in range(size):
        for index, chain in enumerate(chains):
            if used[index] == len(chain):
                continue
            offset = used[index]
            cell = chain[offset]
            if any(position[p] >= used[membership[p]] for p in predecessors[cell]):
                continue
            prior = predecessors[cell] + ([chain[offset - 1]] if offset else [])
            counts = needed[cell]
            for p in prior:
                counts[membership[p]] = max(counts[membership[p]], position[p] + 1)
                for c in range(3):
                    counts[c] = max(counts[c], needed[p][c])
            used[index] += 1
            break
        else:
            return None
    return needed


def find_stack(chains, predecessors, incident):
    """Enumerate interleavings, pruning impossible future LIFO closures."""
    size = len(incident)
    membership = [0] * size
    position = [0] * size
    for index, chain in enumerate(chains):
        for offset, cell in enumerate(chain):
            membership[cell] = index
            position[cell] = offset
    needed = demands(chains, predecessors, membership, position)
    if needed is None:
        return None

    sizes = tuple(map(len, chains))
    used = [0, 0, 0]
    opened = [[] for _ in range(4)]
    latest = [[[] for _ in range(3)] for _ in range(4)]
    core_depth = [0] * 4
    packed = [0] * 4
    stride = sizes[2] + 1
    entry_bits = (size * stride + 1).bit_length()
    failed = set()
    stack = []
    # Core-only pending hinges have a fixed order for a given center prefix.
    # Store only other closers and the core-only stack depth beneath each.
    prepared = [
        [(y, page, membership[y], position[y],
          membership[x] == membership[y] == 2)
         for y, page in neighbors]
        for x, neighbors in enumerate(incident)
    ]

    def push(page, cell, chain_index, offset, core):
        opened[page].append(cell)
        latest[page][chain_index].append(offset)
        if core:
            core_depth[page] += 1
        else:
            entry = cell * stride + core_depth[page] + 1
            packed[page] = (packed[page] << entry_bits) | entry

    def pop(page, chain_index, core):
        opened[page].pop()
        latest[page][chain_index].pop()
        if core:
            core_depth[page] -= 1
        else:
            packed[page] >>= entry_bits

    def visit():
        if len(stack) == size:
            return True
        key = (*used, *packed)
        if key in failed:
            return False
        for index, chain in enumerate(chains):
            offset = used[index]
            if offset == sizes[index]:
                continue
            cell = chain[offset]
            a, b, c = needed[cell]
            if a > used[0] or b > used[1] or c > used[2]:
                continue
            neighbors = prepared[cell]
            for y, page, target_chain, target_offset, _ in neighbors:
                if target_offset < used[target_chain]:
                    if opened[page][-1] != cell:
                        break
                else:
                    # A newly opened hinge must close before every older one.
                    # An older closer forced below the new closer makes this impossible.
                    if any(pending and needed[y][j] > pending[-1]
                           for j, pending in enumerate(latest[page])):
                        break
            else:
                for y, page, target_chain, target_offset, core in neighbors:
                    if target_offset < used[target_chain]:
                        pop(page, index, core)
                    else:
                        push(page, y, target_chain, target_offset, core)
                used[index] += 1
                stack.append(cell)
                if visit():
                    return True
                stack.pop()
                used[index] -= 1
                for y, page, target_chain, target_offset, core in neighbors:
                    if target_offset < used[target_chain]:
                        push(page, cell, index, offset, core)
                    else:
                        pop(page, target_chain, core)
        failed.add(key)
        return False

    return tuple(stack) if visit() else None


def verify(spacers, states, matching):
    width, edges, labels = grid(spacers)
    arrows = list(layer_directions(width, labels))
    center = center_chain(width, arrows)
    predecessors = [[] for _ in range(3 * width)]
    for a, b in arrows:
        predecessors[b].append(a)
    incident = [[] for _ in predecessors]
    for a, b, page in edges:
        incident[a].append((b, page))
        incident[b].append((a, page))

    def shift(cell):
        row, column = divmod(cell, HALF)
        return row * width + column

    left = [(bits, tuple(map(shift, order))) for bits, order in states]
    right = [(bits, tuple(mirror(width, shift(cell)) for cell in order))
             for bits, order in states]
    tested = 0
    witnessed = set()
    for (left_bits, a), (right_bits, b) in product(left, right):
        if matching:
            if left_bits != right_bits or left_bits in witnessed:
                continue
        elif left_bits == right_bits:
            continue
        assert sorted((*a, *b, *center)) == list(range(3 * width))
        tested += 1
        witness = find_stack((a, b, center), predecessors, incident)
        if matching:
            if witness is not None:
                verify_witness(witness, edges, arrows)
                witnessed.add(left_bits)
        else:
            assert witness is None, (left_bits, right_bits, witness)

    if matching:
        assert len(witnessed) == 16
        print(f"t={spacers}: all 16 states witnessed")
    else:
        assert tested == 1204
        print(f"t={spacers}: all {tested} mismatched half-order pairs rejected")


def emit_cutoff():
    width, edges, labels = grid(CUTOFF)
    arrows = set(layer_directions(width, labels))
    center = center_chain(width, arrows)
    states = local_states()
    print(width, HALF, CUTOFF, len(edges), len(states))
    for a, b, side in edges:
        print(a, b, side, int((a, b) in arrows))
    print(*center)
    for bits, order in states:
        state = sum(int(bit) << i for i, bit in enumerate(bits))
        print(state, *order)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--labels", metavar="T", type=int, help="print the full labels at spacer count T")
    mode.add_argument("--cutoff-data", action="store_true", help="emit input for register_four_cutoff.cpp")
    mode.add_argument("--base-only", action="store_true", help="verify the sixteen base witnesses only")
    args = parser.parse_args()
    if args.cutoff_data:
        emit_cutoff()
        return
    if args.labels is not None:
        try:
            _, _, labels = grid(args.labels)
        except ValueError as error:
            parser.error(str(error))
        print(labels)
        return
    start = perf_counter()
    states = local_states()
    verify(BASE, states, matching=True)
    if not args.base_only:
        verify(CUTOFF, states, matching=False)
    print(f"Verification took {perf_counter() - start:.2f} seconds")


if __name__ == "__main__":
    main()
