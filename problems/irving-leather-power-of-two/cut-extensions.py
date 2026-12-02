"""Compare block cut ranges for larger components, using the C++ replay."""
from functools import cache
from itertools import combinations, product
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE / 'cut-four-blocks.py'))
EXECUTABLE = HERE / 'cut-block.local'


@cache
def compressed(size, pair_count):
    command = [EXECUTABLE, str(size), str(pair_count)]
    if size == 6:
        command.append("proper")
    result = subprocess.run(command, text=True, check=True, capture_output=True)
    print("component (size, intact pairs, prefixes, tables):", result.stderr.strip(), flush=True)
    return tuple(tuple(map(int, row.split())) for row in result.stdout.splitlines())


@cache
def boundary(block):
    if len(block) <= 4:
        return BASE['boundary'](block)
    intact = [p for p in range(4) if 2*p in block and 2*p+1 in block]
    singles = sorted({m//2 for m in block} - set(intact))
    ordered = intact + singles
    restrict = [sum(1 << j for j, p in enumerate(ordered) if mask >> p & 1)
                for mask in range(16)]
    return tuple(tuple(row[i] for i in restrict) for row in compressed(len(block), len(intact)))


def products(limit):
    people = set(range(8))
    tables = set()
    partitions = 0
    for size in range(4, limit + 1):
        for first in combinations(range(8), size):
            second = tuple(sorted(people - set(first)))
            if size == 4 and first > second:
                continue
            partitions += 1
            for left, right in product(boundary(first), boundary(second)):
                tables.add(tuple(a * b for a, b in zip(left, right)))
    return partitions, tables


if __name__ == '__main__':
    limit = int(sys.argv[1])
    if limit not in (5, 6):
        raise SystemExit('Choose component size 5 or 6.')
    partitions, tables = products(limit)
    frontier = BASE['pareto'](tables)
    best = max((sum(left[15 ^ t] * right[t] for t in range(16)), left, right)
               for left in frontier for right in frontier)
    print("partitions, product tables, undominated:", partitions, len(tables), len(frontier))
    print("maximum, left, right:", best)
