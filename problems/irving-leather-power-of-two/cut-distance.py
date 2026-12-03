"""Enumerate the head shifts when precisely two marked swaps change."""
from itertools import permutations

men = range(4)
cycles = [p for k in (2, 3, 4) for p in permutations(men, k) if p[0] == min(p)]
shifts = set()


def visit(row, seen, cost):
    for a, b, c, d in permutations(men):
        terminal = {(a, row[b]), (b, row[a]), (c, row[d]), (d, row[c])}
        if seen.isdisjoint(terminal):
            shifts.add(4 + cost)
    for cycle in cycles:
        new = {(i, row[j]) for i, j in zip(cycle, cycle[1:] + cycle[:1])}
        if seen.isdisjoint(new):
            after = row.copy()
            for man, woman in new:
                after[man] = woman
            visit(after, seen | new, cost + len(cycle))


visit(list(men), {(i, i ^ j) for i in men for j in (0, 1)}, 0)
assert shifts == {4, 8}
print(sorted(shifts))
