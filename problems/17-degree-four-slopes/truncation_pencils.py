"""Certify palette-independent obstructions for an assigned coloring."""
from random import Random
from truncated_quartic import DIRECTIONS, cubic_fibers, mode


def verify():
    _, labels, transitions = cubic_fibers()
    rng = Random(11)
    assert sum(color == 3 for _, _, _, color in transitions) == 64
    obstructions = []
    for char in range(1, 64):
        _, nullity = mode(char, labels, transitions, rng)
        if nullity:
            continue
        total = 0
        for collision in DIRECTIONS[:3]:
            _, deficiency = mode(char, labels, transitions, rng,
                                 DIRECTIONS[:3] + (collision,))
            total += deficiency
        if total == 64:
            obstructions.append(char)
    print("Nonvanishing for all distinct ordered directions:", obstructions)
    assert len(obstructions) == 7


if __name__ == "__main__":
    verify()
