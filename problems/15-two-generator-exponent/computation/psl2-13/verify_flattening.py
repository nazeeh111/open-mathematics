"""Check each layer witness by enumerating all 9! permutation monomials."""

from ast import literal_eval
from functools import lru_cache
from itertools import permutations
from pathlib import Path


@lru_cache(None)
def permutation_ranks(rows):
    groups = [set() for _ in range(10)]
    for perm in permutations(range(9)):
        used_rows, used_cols = 0, 0
        for i, j in enumerate(perm):
            if rows[i] & (1 << j):
                used_rows |= 1 << i
                used_cols |= 1 << j
        groups[used_rows.bit_count()].add((used_rows, used_cols))
    return [len(group) for group in groups]


def main():
    lines = Path(__file__).with_name("flattening.txt").read_text().splitlines()
    assert len(lines) == 14
    total = 0
    for expected, line in enumerate(lines[1:-1]):
        layer, lower, record = line.split(" ", 2)
        j, lower = int(layer), int(lower)
        degree, rank, cost, rows = literal_eval(record)
        assert j == expected and permutation_ranks(tuple(rows))[degree] == rank
        dim = sum(row.bit_count() for row in rows)
        blue = 9 - degree
        assert (j, cost) in [(12 - blue, 81 - dim), (blue - 1, dim + 1)]
        assert lower == (rank + cost - 1) // cost
        total += lower
    assert lines[-1] == f"sum {total}"
    print("Independent permutation checks passed; sum of layer bounds:", total)


if __name__ == "__main__":
    main()
