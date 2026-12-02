"""Check coverage and the best noncomplementary profile by direct blocking pairs."""
from itertools import permutations
from pathlib import Path

here = Path(__file__).resolve().parent
lines = (here / 'gap-trade.txt').read_text().splitlines()
classes = [list(map(int,row.split())) for row in lines[1:-1]]
assert len(classes) == 435 and [r[0] for r in classes] == list(range(1,436))
assert sum(r[1] for r in classes)==240 and sum(r[2] for r in classes)==26880
assert sum(r[1]>0 for r in classes)==15 and all(r[-1]==0 for r in classes)
assert lines[-1].endswith('excess 0')

records = (here / 'gap-trade-outside.txt').read_text().splitlines()
best = None
for i, row in enumerate(records):
    if not row.startswith('record '):
        continue
    _, score, _, _, _, omitted, _, code = row.split()
    omitted = int(omitted)
    rounds = [tuple(map(int,s)) for s in records[i+1:i+9]]
    ids = list(range(8))
    assert all(sorted(r)==ids for r in rounds)
    q = rounds.pop(omitted)
    men = [[p[m] for p in rounds] for m in ids]
    women = [[p.index(w) for p in rounds[::-1]] for w in ids]
    for m,g in enumerate(map(int,code)):
        men[m].insert(g,q[m])
        women[q[m]].insert(7 if g==8 else 7-g,m)
    assert all(sorted(r)==ids for r in men+women)
    assert any(men[m].index(w)+women[w].index(m)!=7 for m in ids for w in ids)
    stable = sum(all(women[w].index(m)>women[w].index(p.index(w))
                     for m in ids for w in men[m][:men[m].index(p[m])]) for p in permutations(ids))
    assert stable==int(score)
    best=stable
assert best==int(records[-1].split()[-1])
print('threshold classes',len(classes),'noncomplementary maximum independently attained',best)
