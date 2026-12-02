"""Enumerate every bijection and check blocking pairs using explicit lists."""
from itertools import permutations
from pathlib import Path
import json

here = Path(__file__).resolve().parent
lines = (here / "results.txt").read_text().splitlines()
table = [list(map(int, line.split())) for line in lines[lines.index("best_rank_matrix") + 1:]]
n = len(table)
assert n == 8
ids = range(n)
assert all(sorted(row) == list(ids) for row in table)
assert all(sorted(column) == list(ids) for column in zip(*table))

men = [sorted(ids, key=row.__getitem__) for row in table]
women = [sorted(ids, key=lambda m: -table[m][w]) for w in ids]
stable = []
for p in permutations(ids):
    for m, w in enumerate(p):
        preferred = men[m][:men[m].index(w)]
        if any(women[v].index(m) < women[v].index(p.index(v)) for v in preferred):
            break
    else:
        stable.append(p)
assert len(set(stable)) == len(stable)
max_reported = max(int(line.split()[4]) for line in lines[:3])
assert len(stable) == max_reported
print(json.dumps(dict(men=men, women=women, stable_matchings=stable),
                 separators=(",", ":")))
