"""Enumerate stable bijections directly for every reported attaining gap vector."""
from functools import cache
from itertools import permutations
from pathlib import Path

here = Path(__file__).resolve().parent
ids = range(8)
all_matchings = list(permutations(ids))
inverses = [tuple(p.index(w) for w in ids) for p in all_matchings]


@cache
def count(men, women):
    male = [[row.index(j) for j in ids] for row in men]
    female = [[row.index(i) for i in ids] for row in women]
    total = 0
    for p, inv in zip(all_matchings, inverses):
        for i in ids:
            if any(female[w][i] < female[w][inv[w]] for w in men[i][:male[i][p[i]]]):
                break
        else:
            total += 1
    return total


def evaluate(rounds, omitted, gaps, require_outside=False):
    missing = rounds[omitted]
    kept = rounds[:omitted] + rounds[omitted+1:]
    men = [[r[i] for r in kept] for i in ids]
    women = [[r.index(w) for r in reversed(kept)] for w in ids]
    for i, w in enumerate(missing):
        g = gaps[i]
        men[i].insert(g, w)
        women[w].insert(7 if g == 8 else 7 - g, i)
    ranks = tuple(map(tuple, men)), tuple(map(tuple, women))
    assert all(sorted(row) == list(ids) for side in ranks for row in side)
    if require_outside:
        assert any(men[i].index(w) + women[w].index(i) != 7 for i in ids for w in ids)
    return count(*ranks)


canonical = [[i ^ t for i in ids] for t in ids]
connected = [list(map(int,line)) for line in
             (here / 'latin-connected.txt').read_text().splitlines()[-8:]]
for label, seed in [('xor',canonical), ('connected',connected)]:
    records = (here / f'gap-search-{label}.txt').read_text().splitlines()
    assert len(records) == 8
    for omitted, record in enumerate(records):
        index, _, _, _, best, winner, mixed, mixed_winner, outside, outside_winner = record.split()
        assert int(index) == omitted and len(set(mixed_winner)) > 1
        assert evaluate(seed, omitted, list(map(int, winner))) == int(best)
        assert evaluate(seed, omitted, list(map(int, mixed_winner))) == int(mixed)
        assert evaluate(seed, omitted, list(map(int, outside_winner)), True) == int(outside)
        print(label, omitted, best, mixed, outside, flush=True)
