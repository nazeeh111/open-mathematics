"""Verify smaller width-three caps for internal subhistories."""

from itertools import combinations_with_replacement, permutations
from math import prod
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


CAPS = {
    5: 18,
    6: 24,
    7: 30,
    8: 39,
    9: 45,
    10: 51,
    11: 60,
    12: 66,
    13: 78,
    14: 84,
    15: 96,
    16: 102,
    17: 108,
    18: 118,
    19: 128,
    20: 139,
    21: 150,
    22: 160,
    23: 176,
    24: 184,
}


def check_two_units():
    cycles = [c for n in (2, 3, 4) for c in permutations(range(4), n) if c[0] == min(c)]
    counts = [0] * 5

    def extend(matching, used, previous, depth):
        counts[depth] += 1
        for cycle in cycles:
            if previous.isdisjoint(cycle):
                continue
            next_matching = matching[:]
            added = set()
            for index, man in enumerate(cycle):
                next_matching[man] = matching[cycle[index - 1]]
                added.add((man, next_matching[man]))
            if used.isdisjoint(added):
                extend(next_matching, used | added, set(cycle), depth + 1)

    extend(
        list(range(4)), {(i, j) for i in range(4) for j in (i, i ^ 1)}, set(range(4)), 0
    )
    assert counts == [1, 6, 16, 8, 0]
    return counts


def main():
    print("Two-unit chain prefixes:", *check_two_units(), flush=True)
    for r, cap in CAPS.items():
        count = 0
        for lens in combinations_with_replacement(range(1, r + 1), 3):
            if sum(lens) != r or prod(x + 1 for x in lens) <= cap:
                continue
            check = subprocess.run(
                [HERE / "sparse-width3.local", str(cap), *map(str, lens)],
                text=True,
                capture_output=True,
                check=True,
            )
            assert check.stdout.split()[0] == "pass"
            count += 1
        print(r, cap, count, flush=True)


if __name__ == "__main__":
    main()
