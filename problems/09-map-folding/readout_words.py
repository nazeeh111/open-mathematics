"""Check the physical left-to-right readouts used in the grammar lower bounds."""

from itertools import product

from clause_bank import verify
from mirror_bank import make_grid


def check_passes(states, passes):
    bank = make_grid(len(states), states, passes, both_ends=True)
    assert verify(bank, states * passes)
    rank = {cell: i for i, cell in enumerate(bank.order)}
    # Sort entire frames by physical position; retain the transported port
    # names and ordered pairs within each frame, including their polarity.
    frames = sorted(
        bank.readouts, key=lambda ports: min(a % bank.width for a, _ in ports)
    )
    word = tuple(
        "".join(str(int(rank[a] < rank[b])) for a, b in ports) for ports in frames
    )
    expected = tuple(
        symbol
        for i in range(passes)
        for symbol in (states if i % 2 == 0 else reversed(states))
    )
    assert word == expected
    return word


if __name__ == "__main__":
    legal = tuple(f"{i:03b}" for i in range(7))
    for passes in (3, 5):
        words = {check_passes(states, passes) for states in product(legal, repeat=2)}
        assert len(words) == 49
        print(f"All 49 words verified at {passes} passes.")
    print("Five-pass example:", *check_passes(("010", "100", "110", "001"), 5))
