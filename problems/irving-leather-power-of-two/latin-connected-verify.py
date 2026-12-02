"""Count stable matchings for the seed and a best edited profile by exhaustive bijections."""
from itertools import permutations
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
ids = list(range(8))
lines = (here / 'latin-connected.txt').read_text().splitlines()
rounds = [list(map(int, s)) for s in lines[-8:]]
assert all(sorted(row) == ids for row in rounds)
men = [list(col) for col in zip(*rounds)]
assert all(sorted(row) == ids for row in men)
women = [[row.index(w) for row in rounds[::-1]] for w in ids]
reachable = {0}
while True:
    other = set().union(*(set(men[m][:4]) for m in reachable))
    expanded = {m for m in ids if set(men[m][:4]) & other}
    if expanded == reachable:
        break
    reachable = expanded
assert reachable == set(ids)


def count(males, females):
    return sum(all(females[v].index(i) > females[v].index(p.index(v))
                   for i in ids for v in males[i][:males[i].index(p[i])])
               for p in permutations(ids))


baseline = count(men, women)
assert baseline == 250
print('connected baseline', baseline)
edited = men.copy()
edited[0] = men[0].copy()
edited[0][0], edited[0][1] = edited[0][1], edited[0][0]
assert count(edited, women) == 236
print('swapped first two choices of man zero', 236)
if sys.argv[1:] == ['--seed-only']:
    raise SystemExit(0)
results = [line.split() for line in (here / 'latin-connected-edits.txt').read_text().splitlines()]
assert {(int(row[0]), int(row[1])) for row in results} == {(i, j) for i in ids for j in ids}
# Independently recount one representative for each distinct local maximum.
for peak in sorted({int(row[2]) for row in results}):
    row = next(row for row in results if int(row[2]) == peak)
    i, w = map(int, row[:2])
    edited_m, edited_w = men.copy(), women.copy()
    edited_m[i], edited_w[w] = [list(map(int, s)) for s in row[4:6]]
    assert sorted(edited_m[i]) == sorted(edited_w[w]) == ids
    assert count(edited_m, edited_w) == peak
    print('edited maximum', peak, 'verified at', i, w)
