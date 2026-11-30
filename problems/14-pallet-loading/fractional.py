"""Exact witnesses for the fractional packing gap at width 22."""

WIDTH = 22
SEED_HEIGHT = 32
PERIOD = 20
ORIENTATIONS = ((4, 5), (5, 4))
ALL_VACANCIES = (1 << 4) - 1
FULL_ROW = (1 << WIDTH) - 1


def fractional_seed():
    """Yield (x, y, width, height, quarter-weight) in the 22×32 seed."""
    # List one representative of each reflection orbit on a 32×22 board.
    groups = (
        (4, 5, (10, 12, 14), (4, 8), 1),
        (5, 4, (10, 12), (4,), 1),
        (4, 5, (0, 4, 8), (0, 5), 2),
        (5, 4, (0, 5, 10, 12), (0,), 2),
        (5, 4, (0, 5), (4, 8), 2),
    )
    for width, height, xs, ys, weight in groups:
        for x in xs:
            for y in ys:
                for a in sorted({x, SEED_HEIGHT - width - x}):
                    for b in sorted({y, WIDTH - height - y}):
                        yield b, a, height, width, weight


def tiled_strip(bottom):
    """Yield unit-weight placements in a fully tiled 22×20 strip."""
    left = 0
    for width, height in ((4, 5),) * 3 + ((5, 4),) * 2:
        for y in range(bottom, bottom + PERIOD, height):
            yield left, y, width, height, 4
        left += width


def integer_seed():
    """Yield unit-weight placements of 34 disjoint tiles in the seed."""
    for y in range(0, 12, 4):
        for x in range(0, 20, 5):
            yield x, y, 5, 4, 4
    yield from tiled_strip(12)


def _anchor_masks(x):
    for width, height in ORIENTATIONS:
        if x + width <= WIDTH:
            yield sum(((1 << width) - 1) << (x + dy * WIDTH) for dy in range(height))


ANCHOR_MASKS = tuple(tuple(_anchor_masks(x)) for x in range(WIDTH))


def _advance_row(frontier, y):
    """Process one row, with unrestricted continuation past the top."""
    pending = list(frontier)
    visited = set(frontier)
    next_frontier = set()
    while pending:
        occupied, vacancies = pending.pop()
        free = FULL_ROW & ~occupied
        if not free:
            next_frontier.add((occupied >> WIDTH, vacancies))
            continue

        first = free & -free
        x = first.bit_length() - 1
        choices = [
            (occupied | mask, vacancies)
            for mask in ANCHOR_MASKS[x]
            if not occupied & mask
        ]
        if x % 5 < 2 and y % 5 < 2:
            vacancy = 1 << (x % 5 + 2 * (y % 5))
            if not vacancies & vacancy:
                choices.append((occupied | first, vacancies | vacancy))

        for choice in choices:
            if choice not in visited:
                visited.add(choice)
                pending.append(choice)
    return next_frontier


def frontier_checkpoints():
    """Compute the reachable states at heights 32 and 52 for the period proof.

    The four allowed vacancy bits correspond to the residue pairs {0,1}²
    modulo 5. A packing with exactly four vacancies must use each bit once
    by the residue table rigidity lemma. A state with empty occupancy and
    all bits set is a packing with exactly those vacancies.
    """
    frontier = {(0, 0)}
    for y in range(SEED_HEIGHT):
        frontier = _advance_row(frontier, y)
    seed_frontier = frontier
    for y in range(SEED_HEIGHT, SEED_HEIGHT + PERIOD):
        frontier = _advance_row(frontier, y)
    return seed_frontier, frontier
