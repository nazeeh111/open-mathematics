"""Construct and check register folds with independently selected resets."""
import argparse
from functools import lru_cache
from itertools import product
import json
from pathlib import Path

from arbitrary_reset_sound import reset_bank
from clause_bank import Bank, build_bank, verify
from mirror_bank import make_grid
from register_copy import layer_directions
from strip_join import hinges

WORDS = tuple(f"{i:03b}" for i in range(7))


@lru_cache
def witnesses():
    return json.loads(Path(__file__).with_name("reset_blocks.json").read_text())


def block_order(states, first, reset):
    """Return the two paired arms in local row-major cell numbering."""
    if reset:
        table = witnesses()["prefix" if first else "interior"]
        return tuple(map(int, table["".join(states)].split()))
    if first:
        # Reverse the order inside each consecutive pair to obtain seam phase 1.
        base = make_grid(2, states).order
        return tuple(base[i ^ 1] for i in range(len(base)))

    bank = build_bank([2, 2], states)
    width = 2 * bank.width
    order = []
    for cell in bank.order:
        row, col = divmod(cell, bank.width)
        left = row * width + col
        right = row * width + width - 1 - col
        order.extend((left, right) if (row + col) % 2 else (right, left))
    return tuple(order)


def fold_register(states, resets):
    frames = len(states)
    if frames < 2 or frames % 2 or any(word not in WORDS for word in states):
        raise ValueError("supply an even positive number of legal three-bit words")
    resets = frozenset(resets)
    width, labels, _ = reset_bank(frames, resets)
    local = build_bank([2] * frames)

    def lift(cell, right):
        row, col = divmod(cell, local.width)
        col += 2
        return row * width + (width - 1 - col if right else col)

    ports = tuple(tuple((lift(a, side), lift(b, side)) for a, b in triple)
                  for side in (False, True) for triple in local.readouts)
    order = []
    for i in range(0, frames, 2):
        first = i == 0
        size = 56 if first else 52
        offset = 0 if first else 2 + 13 * i
        for cell in block_order(states[i:i+2], first, i + 1 in resets):
            row, col = divmod(cell, size)
            target = offset + col if col < size // 2 else width - offset - size + col
            order.append(row * width + target)
    return Bank(width, labels, ports, tuple(order))


def check_exposure(states, first, reset):
    """Check the interface ranks against the actual private hinges of a block."""
    frames = 2 if first else 4
    number = frames - 1
    width, labels, _ = reset_bank(frames, (number,) if reset else ())
    size = 56 if first else 52
    offset = (width - size) // 2
    half = size // 2
    order = block_order(states, first, reset)
    assert sorted(order) == list(range(3 * size))
    rank = {cell: i for i, cell in enumerate(order)}
    incoming = (size - 1, 0, 3 * size - 1, 2 * size, size, 2 * size - 1)
    outgoing = (size + half, size + half - 1, 2 * size + half - 1,
                2 * size + half, half - 1, half)
    ports = outgoing if first else incoming + outgoing
    positions = [rank[cell] for cell in ports]
    assert positions == sorted(positions)

    def crop(cell):
        row, col = divmod(cell, width)
        return row * size + col - offset if offset <= col < width - offset else None

    for (a, b), (_, _, page) in zip(layer_directions(width, labels), hinges(3, width)):
        a, b = crop(a), crop(b)
        if a is None or b is None or {a % size, b % size} == {half - 1, half}:
            continue
        assert rank[a] < rank[b]
        if page == 1:
            assert not any(rank[a] < position < rank[b] for position in positions)


def outputs(states, resets):
    return tuple(word[:2] + "0" if i in resets else word
                 for i, word in enumerate(states, 1))


def check():
    for first, reset in product((False, True), repeat=2):
        for pair in product(WORDS, repeat=2):
            check_exposure(pair, first, reset)
            states = pair if first else ("001", "100") + pair
            resets = (len(states) - 1,) if reset else ()
            bank = fold_register(states, resets)
            assert verify(bank, states + outputs(states, resets))
    print("Verified 196 two-frame block cases, including rank orders and exposure.")
    states = ("101", "010", "011", "000", "001", "101")
    for bits in product((False, True), repeat=3):
        resets = [2*i+1 for i, flag in enumerate(bits) if flag]
        assert verify(fold_register(states, resets), states + outputs(states, resets))
    print("Verified all eight programs on a six-frame example.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--reset", type=int, nargs="*", default=[])
    parser.add_argument("states", nargs="*")
    args = parser.parse_args()
    if args.check:
        check()
    else:
        bank = fold_register(args.states, args.reset)
        print(bank.width, bank.labels)
        print("right readouts:", *outputs(args.states, args.reset))
        print("layer order:", *bank.order)
