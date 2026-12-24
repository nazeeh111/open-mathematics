"""Attainment and separation of the two restrictions on eighteen wires."""
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
sys.path.insert(0, str(HERE.parent))

import check
import formula
from basis import require
from tests import routed, run


def count_eight(rows):
    # Use the sorted pair after the first matching. With eight routed
    # variables one pair has two fixed values, either 00, 01 or 11.
    total = 0
    for inactive in range(9):
        for x, y in ((0, 0), (0, 1), (1, 1)):
            for live in product(range(2), repeat=8):
                choice = iter(live)
                free = ones = 0
                for k, (i, j) in enumerate(rows[0]):
                    if k == inactive:
                        ones |= x << i | y << j
                    elif next(choice):
                        free |= 1 << j
                    else:
                        free |= 1 << i
                        ones |= 1 << j
                total += routed(free, ones, rows[1:4])
    return total


def verify():
    rows = check.read_network(HERE/"nine.txt", 18, 11)
    require(sum(map(len, rows)) == 90 and len(rows[0]) == 9, "example size")
    check.check(18, rows)
    require(formula.compare(18, rows[:3]) == 1, "three-layer example")
    for x in range(512):
        word = (x << 3) | (63 << 12)
        require(run(word, rows[:3]) == word, "the centre must pass unchanged")
    require(count_eight(rows) == 0, "also falls under the four-layer condition")
    previous = check.read_network(HERE.parent/"example.txt", 18, 11)
    require(formula.compare(18, previous[:3]) == 0, "unexpected routing")
    require(count_eight(previous) > 0, "missing routing")
    print("The eleven-layer examples separate the two restrictions", flush=True)


if __name__ == "__main__":
    verify()
