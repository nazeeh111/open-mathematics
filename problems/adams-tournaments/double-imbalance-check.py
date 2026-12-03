"""Check all 16 marked extensions of the first order with unequal paired weights."""
from pathlib import Path
from runpy import run_path

paired = run_path(str(Path(__file__).with_name("paired-extension.py")))
double = paired["double"]
cycles = paired["cycles"]
base = [6, 12, 8, 1]
n = len(base)
rows = double(base)
endpoints = [[0] * len(rows) for _ in rows]


def paths(start, vertex, free, length):
    endpoints[length][start] += 1
    endpoints[length][vertex] += 1
    options = rows[vertex] & free
    while options:
        bit = options & -options
        options ^= bit
        paths(start, bit.bit_length() - 1, free ^ bit, length + 1)


for v in range(len(rows)):
    paths(v, v, ((1 << len(rows)) - 1) ^ (1 << v), 0)
first = next(k for k, row in enumerate(endpoints)
             if any(row[j] != row[n+j] for j in range(n)))
assert first == 6
worst = None
for mask in range(1 << n):
    extension = [r | (0 if mask >> j & 1 else 1 << n) for j, r in enumerate(base)]
    graph = double(extension + [mask])
    before = cycles(graph)
    graph[n] ^= 1 << (2*n + 1)
    graph[2*n + 1] ^= 1 << n
    after = cycles(graph)
    diffs = [after[k+3] - before[k+3] for k in range(len(rows))]
    for k, row in enumerate(endpoints):
        signed = sum((1 if mask >> j & 1 else -1) * (row[j] - row[n+j])
                     for j in range(n)) - row[-1]
        assert 2 * diffs[k] == signed < 0
    worst = sum(diffs) if worst is None else max(worst, sum(diffs))
assert worst == -2063
print("extensions", 1 << n, "first unequal path length", first, "largest total change", worst)
