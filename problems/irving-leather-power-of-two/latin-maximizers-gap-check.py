"""Directly verify the noncomplementary gap records against all 8! bijections."""
from itertools import permutations
from pathlib import Path

ids=list(range(8))
here=Path(__file__).resolve().parent
lines=(here/'latin-maximizers-gap.txt').read_text().splitlines()
best=None
for k,line in enumerate(lines):
    if not line.startswith('record '):
        continue
    _, score, _, gaps=line.split()
    rounds=[tuple(map(int,s)) for s in lines[k+1:k+9]]
    q=rounds.pop()
    men=[[p[i] for p in rounds] for i in ids]
    women=[[p.index(w) for p in reversed(rounds)] for w in ids]
    for i,g in enumerate(map(int,gaps)):
        men[i].insert(g,q[i])
        women[q[i]].insert(7 if g==8 else 7-g,i)
    assert all(sorted(r)==ids for r in men+women)
    assert any(men[i].index(w)+women[w].index(i)!=7 for i in ids for w in ids)
    actual=sum(all(women[w].index(i)>women[w].index(p.index(w))
                   for i in ids for w in men[i][:men[i].index(p[i])])
               for p in permutations(ids))
    assert actual==int(score)
    best=actual
assert best==int(lines[-1].split()[-1])
print('direct noncomplementary witness',best)
