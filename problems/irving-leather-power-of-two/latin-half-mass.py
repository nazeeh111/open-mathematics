"""Independent mass checks for the graph and ordered-factor enumerations."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import factorial, prod
from pathlib import Path

here = Path(__file__).resolve().parent
rows = [sum(1 << j for j in s) for s in combinations(range(8), 4)]


@cache
def count_labeled(degrees):
    if all(d == 4 for d in degrees):
        return 1
    return sum(count_labeled(tuple(sorted(d + ((row >> j) & 1) for j, d in enumerate(degrees))))
               for row in rows if all(d < 4 or not (row >> j & 1) for j, d in enumerate(degrees)))


def automorphisms(matrix):
    # Map the rows in given order; matched column projections must have identical multiplicities.
    columns = tuple(sum(((row >> j) & 1) << i for i, row in enumerate(matrix)) for j in range(8))
    prefixes = [sorted(x & ((1 << (k + 1)) - 1) for x in columns) for k in range(8)]
    column_maps = prod(factorial(v) for v in Counter(columns).values())

    def extend(k, used, projection):
        if k == 8:
            return column_maps
        total = 0
        for i, row in enumerate(matrix):
            if used >> i & 1:
                continue
            following = [x | (((row >> j) & 1) << k) for j, x in enumerate(projection)]
            if sorted(following) == prefixes[k]:
                total += extend(k+1, used | (1 << i), following)
        return total
    return extend(0, 0, [0] * 8)


def load(name):
    return [list(map(int, s.split())) for s in (here / name).read_text().splitlines()]


graphs, results = load('latin-half-graphs.txt'), load('latin-half-results.txt')
assert len(graphs) == len(results) == 194
graph_mass = schedule_mass = 0
for i, (matrix, result) in enumerate(zip(graphs, results), start=1):
    assert result[0] == i
    graph_size, rem = divmod(factorial(8) ** 2, automorphisms(matrix))
    assert rem == 0
    graph_mass += graph_size
    schedule_mass += graph_size * result[1] * result[2]
assert graph_mass == count_labeled((0,) * 8)
reduced, rem = divmod(schedule_mass, factorial(8) * factorial(7))
assert rem == 0
print("labeled middle graphs", graph_mass)
print("labeled ordered Latin schedules", schedule_mass)
print("reduced Latin squares", reduced)
