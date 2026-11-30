"""Verify the width-twelve gate (x, y) -> (x, x OR y)."""

from itertools import product

from betweenness import orders
from closure import close, problem
from register_copy import LOCAL_LABELS, LOCAL_WIDTH, embed, layer_directions, readout, state_orders
from register_distance import verify_witness
from strip_join import hinges


WIDTH = 12
LABELS = "101011111110000000000110111010110011011100010010101011010"
# State integers put the first bit in the low position.
EXPECTED = (0, 3, 2, 3)


def rank_orders(chains, arcs, pairs):
    """Independent exact search using active opener ranks and direct inequalities."""
    chain_links = [(a, b, None) for chain in chains for a, b in zip(chain, chain[1:])]
    reach = close(WIDTH, arcs + chain_links, pairs)
    if reach is None:
        return
    size = 3 * WIDTH
    predecessors = [
        sum(1 << a for a in range(size) if reach[a] >> b & 1)
        for b in range(size)
    ]
    incident = [[] for _ in range(size)]
    for a, b, page in arcs:
        incident[a].append((b, page, True))
        incident[b].append((a, page, False))

    in_chain = {cell for chain in chains for cell in chain}
    free = tuple(cell for cell in range(size) if cell not in in_chain)
    heads = [0, 0]
    active = [0] * 4
    rank = [-1] * size
    stack = []

    def visit(used):
        depth = len(stack)
        if depth == size:
            yield tuple(stack)
            return
        candidates = [(i, chain[heads[i]]) for i, chain in enumerate(chains)
                      if heads[i] < len(chain)]
        candidates.extend((None, cell) for cell in free if rank[cell] < 0)
        for i, cell in candidates:
            if predecessors[cell] & ~used:
                continue
            # A hinge closing here alternates precisely with an active hinge
            # whose opening endpoint is strictly above its own opener.
            if any(active[page] >> (rank[other] + 1)
                   for other, page, opening in incident[cell] if not opening):
                continue
            changes = [(page, 1 << (depth if opening else rank[other]))
                       for other, page, opening in incident[cell]]
            for page, bit in changes:
                active[page] ^= bit
            if i is not None:
                heads[i] += 1
            rank[cell] = depth
            stack.append(cell)
            yield from visit(used | 1 << cell)
            stack.pop()
            rank[cell] = -1
            if i is not None:
                heads[i] -= 1
            for page, bit in changes:
                active[page] ^= bit

    yield from visit(0)


def main():
    edges = list(hinges(3, WIDTH))
    arcs, pairs = problem(WIDTH, LABELS)
    directions = [(a, b) for a, b, _ in arcs]
    actual_module_arrows = [set(), set()]
    for a, b in directions:
        if a % WIDTH < 5 and b % WIDTH < 5:
            actual_module_arrows[0].add((a, b))
        elif a % WIDTH >= 7 and b % WIDTH >= 7:
            actual_module_arrows[1].add((a, b))
    local_directions = list(layer_directions(LOCAL_WIDTH, LOCAL_LABELS))
    for side, (offset, flags) in enumerate(((0, 0), (7, 2))):
        assert actual_module_arrows[side] == {
            tuple(embed(arrow, WIDTH, offset, flags)) for arrow in local_directions
        }

    states = {x + 2 * y: order for order in state_orders() for x, y in [readout(order)]}
    assert set(states) == set(range(4))
    counts = [[0] * 4 for _ in range(4)]
    for left_state, right_state in product(range(4), repeat=2):
        left = embed(states[left_state], WIDTH, 0)
        right = embed(states[right_state], WIDTH, 7, transform=2)
        chains = left, right
        links = [(a, b) for chain in chains for a, b in zip(chain, chain[1:])]
        witnesses = set(orders(WIDTH, directions + links))
        assert witnesses == set(rank_orders(chains, arcs, pairs))
        assert len(witnesses) == (2 if right_state == EXPECTED[left_state] else 0)
        for witness in witnesses:
            verify_witness(witness, edges, directions)
        counts[left_state][right_state] = len(witnesses)

    print(f"3 x {WIDTH}, MV labels {LABELS}")
    print("Input x = [A0 < A4], y = [B1 < B4].")
    print("Output x' = [A11 < A7], y' = [B10 < B7].")
    print("Compatibility counts in row and column order 00, 10, 01, 11:")
    for row in counts:
        print(" ".join(map(str, row)))
    print("Eight full folds agree across two exact searches.")
    print("x' = x and y' = x OR y, equivalently NAND on NOT x and NOT y.")


if __name__ == "__main__":
    main()
