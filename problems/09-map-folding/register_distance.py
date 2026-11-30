"""Verify the base and cutoff of the distance-independent register copier."""

import argparse
from itertools import combinations, product

from register_copy import LOCAL_LABELS, LOCAL_WIDTH, embed, layer_directions, state_orders
from strip_join import hinges


BASE = 2
CUTOFF = 100


def grid(spacers):
    """Build the full grid and its labels in repository hinge order."""
    if spacers < 2 or spacers % 2:
        raise ValueError("the spacer count must be even and at least two")
    width = 2 * LOCAL_WIDTH + spacers
    left_terminal = LOCAL_WIDTH - 1
    right_terminal = LOCAL_WIDTH + spacers
    edges = list(hinges(3, width))
    directions = {}

    def direct(earlier, later):
        a, b = sorted((earlier, later))
        assert (a, b) not in directions
        directions[a, b] = earlier == a

    for offset, transform in ((0, 0), (right_terminal, 2)):
        for arrow in layer_directions(LOCAL_WIDTH, LOCAL_LABELS):
            direct(*embed(arrow, width, offset, transform))

    for row in range(3):
        for column in range(left_terminal, right_terminal):
            a = row * width + column
            b = a + 1
            plus = (column == right_terminal - 1) != (row == 1)
            if plus:
                direct(a, b)
            else:
                direct(b, a)
        if row < 2:
            for column in range(left_terminal + 1, right_terminal):
                upper = row * width + column
                direct(upper + width, upper)

    assert directions.keys() == {(a, b) for a, b, _ in edges}
    assert len(edges) == 5 * width - 3
    labels = "".join(
        str(int(not directions[a, b]) ^ (sum(divmod(a, width)) % 2))
        for a, b, _ in edges
    )
    return width, edges, labels


def spacer_order(width, arrows):
    """Check the proposed total spacer order against reachability in the grid."""
    forward = [[] for _ in range(3 * width)]
    for earlier, later in arrows:
        forward[earlier].append(later)

    columns = range(LOCAL_WIDTH, width - LOCAL_WIDTH)
    chain = tuple(2 * width + col for col in reversed(columns))
    chain += tuple(width + col for col in columns)
    chain += tuple(reversed(columns))

    for first, second in zip(chain, chain[1:]):
        seen = {first}
        pending = [first]
        while pending and second not in seen:
            for other in forward[pending.pop()]:
                if other not in seen:
                    seen.add(other)
                    pending.append(other)
        assert second in seen, (width, first, second)
    return chain


def find_stack(chains, prerequisites, incident):
    """Try each available chain head, closing same-page hinges in LIFO order."""
    limits = tuple(map(len, chains))
    used_lengths = [0] * len(chains)
    open_hinges = [[] for _ in range(4)]
    stack = []

    def visit(used):
        if len(stack) == len(incident):
            return True
        for chain_index, chain in enumerate(chains):
            position = used_lengths[chain_index]
            if position == limits[chain_index]:
                continue
            cell = chain[position]
            if prerequisites[cell] & ~used:
                continue
            neighbors = incident[cell]
            if any(used >> other & 1 and open_hinges[side][-1] != cell
                   for other, side in neighbors):
                continue

            for other, side in neighbors:
                if used >> other & 1:
                    open_hinges[side].pop()
                else:
                    open_hinges[side].append(other)
            stack.append(cell)
            used_lengths[chain_index] += 1

            if visit(used | 1 << cell):
                return True

            used_lengths[chain_index] -= 1
            stack.pop()
            for other, side in neighbors:
                if used >> other & 1:
                    open_hinges[side].append(cell)
                else:
                    open_hinges[side].pop()
        return False

    return tuple(stack) if visit(0) else None


def verify_witness(witness, edges, arrows):
    """Check arrows and alternation directly, independently of the LIFO test."""
    assert sorted(witness) == list(range(len(witness)))
    rank = {cell: i for i, cell in enumerate(witness)}
    assert all(rank[a] < rank[b] for a, b in arrows)
    pages = [[] for _ in range(4)]
    for a, b, side in edges:
        pages[side].append(sorted((rank[a], rank[b])))
    for page in pages:
        for (a, b), (c, d) in combinations(page, 2):
            assert not (a < c < b < d or c < a < d < b)


def verify(spacers, matching):
    width, edges, labels = grid(spacers)
    arrows = list(layer_directions(width, labels))
    center = spacer_order(width, arrows)
    incident = [[] for _ in range(3 * width)]
    for a, b, side in edges:
        incident[a].append((b, side))
        incident[b].append((a, side))
    prerequisites = [0] * len(incident)
    for a, b in arrows:
        prerequisites[b] |= 1 << a
    states = state_orders()
    left = [embed(state, width, 0) for state in states]
    right = [embed(state, width, LOCAL_WIDTH + spacers, transform=2) for state in states]

    tested = 0
    for i, j in product(range(4), repeat=2):
        if (i == j) != matching:
            continue
        chains = left[i], right[j], center
        assert sorted(cell for chain in chains for cell in chain) == list(range(3 * width))
        witness = find_stack(chains, prerequisites, incident)
        if matching:
            assert witness is not None, (spacers, i, j)
            verify_witness(witness, edges, arrows)
        else:
            assert witness is None, (spacers, i, j, witness)
        tested += 1
    print(f"{spacers} spacers, width {width}: {tested} "
          + ("matching pairs witnessed" if matching else "mismatched pairs rejected"),
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--labels", metavar="T", type=int, help="print the full labels for T spacers")
    args = parser.parse_args()
    if args.labels is not None:
        try:
            _, _, labels = grid(args.labels)
        except ValueError as error:
            parser.error(str(error))
        print(labels)
        return
    verify(BASE, matching=True)
    verify(CUTOFF, matching=False)


if __name__ == "__main__":
    main()
