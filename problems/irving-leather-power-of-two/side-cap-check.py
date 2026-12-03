"""Verify oriented prefix bounds on all full cuts of the archived braid words."""
from pathlib import Path
import runpy
import sys

here = Path(__file__).resolve().parent
cuts = runpy.run_path(str(here / 'aligned-tail-check.py'))['antichains']
def load_table(name):
    result = {}
    for line in (here / name).read_text().splitlines():
        data = list(map(int, line.split()))
        assert len(data) == 55
        result[tuple(data[:6])] = data[6:]
    return result

table = load_table("side-cap.txt")
rank_tables = {q: load_table(f"side-cap-rank-{q}.txt") for q in (2,3,4)} if "--ranks" in sys.argv else {}
rank_checks = 0


def counts(word):
    b = [1]*256
    for x in word:
        b = [b[s & ~x] + (b[s] if not x & ~s else 0) for s in range(256)]
    return b


checked = 0
checked_ranks = 0
excluded_cuts = 0
for line in (here / 'braid-splice-histories.txt').read_text().splitlines():
    words = list(map(int, line.split()[2:]))
    real = counts(words)[255]
    full = cuts(words)
    levels = {}
    for head in sorted(h for _,h,_ in full):
        levels[head] = max([0]+[n+1 for h,n in levels.items() if h & ~head == 0])
    top = max(levels.values(),default=-1)
    clean_ranks = set()
    for cut, head, tail in full:
        pairs = sorted(x for i,x in enumerate(words) if cut >> i & 1)
        domains = [sum(p for i,p in enumerate(pairs) if m >> i & 1) for m in range(16)]
        keys = []
        for indices, order, q in ((head, range(len(words)), top-levels[head]), (tail, reversed(range(len(words))), levels[head])):
            prefix = [words[i] for i in order if indices >> i & 1]
            F = counts(prefix)
            local = [F[d] for d in domains]
            key = tuple(local[m]-1 for m in (3,5,9,6,10,12))
            keys.append(key)
            assert sum(local) + table[key][48-2*len(prefix)] >= real
            if q in rank_tables:
                assert sum(local) + rank_tables[q][key][48-2*len(prefix)] >= real
                rank_checks += 1
            checked += 1
        if "--canonical" in sys.argv:
            bad = any(a == 6 and b >= 4 or b == 6 and a >= 4
                      for a,b in zip(keys[0],reversed(keys[1])))
            if bad:
                excluded_cuts += 1
            else:
                clean_ranks.add(levels[head])
    if "--canonical" in sys.argv:
        assert clean_ranks == set(levels.values())
        checked_ranks += len(clean_ranks)
print('oriented full cuts checked', checked)

if rank_tables:
    print("oriented directional rank checks",rank_checks)

if "--canonical" in sys.argv:
    print("rank levels retaining a cut",checked_ranks,"noncanonical cuts",excluded_cuts)
