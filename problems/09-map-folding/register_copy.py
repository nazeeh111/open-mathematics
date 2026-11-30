"""Verify a width-ten copier for two independent order comparisons."""

from itertools import product

from betweenness import orders
from strip_join import hinges


LOCAL_WIDTH = 5
LOCAL_LABELS = "1010111110111010101010"
FULL_LABELS = "10101111110000000110111010110111000100101011010"


def layer_directions(width, labels):
    """Interpret 0 as mountain and 1 as valley in repository hinge order."""
    for (a, b, _), sign in zip(hinges(3, width), labels, strict=True):
        parity = sum(divmod(a, width)) % 2
        yield (b, a) if int(sign) ^ parity else (a, b)


def readout(order):
    rank = {cell: i for i, cell in enumerate(order)}
    return int(rank[0] < rank[4]), int(rank[6] < rank[9])


def embed(order, width, offset, transform=0):
    flip_rows, flip_columns, invert_ranks = (bool(transform & mask) for mask in (1, 2, 4))
    embedded = []
    for cell in reversed(order) if invert_ranks else order:
        row, column = divmod(cell, LOCAL_WIDTH)
        if flip_rows:
            row = 2 - row
        if flip_columns:
            column = LOCAL_WIDTH - 1 - column
        embedded.append(row * width + offset + column)
    return embedded


def state_orders():
    states = sorted(orders(LOCAL_WIDTH, layer_directions(LOCAL_WIDTH, LOCAL_LABELS)))
    assert [readout(order) for order in states] == [(1, 1), (0, 1), (0, 0), (1, 0)]
    return states


def joined_orders(left, right, directions):
    comparisons = list(zip(left, left[1:])) + list(zip(right, right[1:])) + list(directions)
    yield from orders(2 * LOCAL_WIDTH, comparisons)


def cell_name(cell, width):
    row, column = divmod(cell, width)
    return "ABC"[row] + str(column)


def main():
    width = 2 * LOCAL_WIDTH
    states = state_orders()
    left = [embed(state, width, 0) for state in states]
    right = [embed(state, width, LOCAL_WIDTH, transform=2) for state in states]
    across = [(row * width + 4, row * width + 5) for row in range(3)]
    seam = [(b, a) if row % 2 == 0 else (a, b) for row, (a, b) in enumerate(across)]
    full_directions = list(layer_directions(width, FULL_LABELS))
    assert [(a, b) for a, b in full_directions if (a % width < 5) != (b % width < 5)] == seam

    print(f"3 x {LOCAL_WIDTH}: {len(states)} local folds, readouts 11, 01, 00, 10")
    matrix = []
    witnesses = []
    for i, upper in enumerate(left):
        counts = []
        for j, lower in enumerate(right):
            folds = list(joined_orders(upper, lower, seam))
            counts.append(len(folds))
            assert len(folds) == (2 if i == j else 0)
            for fold in folds:
                rank = {cell: k for k, cell in enumerate(fold)}
                assert all(rank[a] < rank[b] for a, b in full_directions)
            if folds:
                witnesses.append((readout(states[i]), folds[0]))
        matrix.append(counts)

    print("3 x 10 compatibility counts:")
    for row in matrix:
        print(" ".join(map(str, row)))
    for (first, second), witness in witnesses:
        print(f"{first}{second}: " + " ".join(cell_name(cell, width) for cell in witness))


if __name__ == "__main__":
    main()
