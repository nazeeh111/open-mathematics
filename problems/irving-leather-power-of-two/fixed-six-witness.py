"""Directly recount each specifically noncomplementary near-full construction."""
import json
from itertools import permutations
from pathlib import Path

here=Path(__file__).resolve().parent
ids=list(range(8))
for name in ('fixed-six-outside-1.txt','fixed-six-outside-4.txt','fixed-six-outside25.txt'):
    lines=(here/name).read_text().splitlines()
    expected=int(next(s for s in lines if s.startswith('both_inverted_path_max')).split()[1])
    if expected==0:
        print(name,'no qualifying construction');continue
    men,women=[[list(map(int,row)) for row in line.split()[1:]] for line in lines if line.startswith('rankings')]
    assert all(sorted(r)==ids for r in men+women)
    d=int(lines[0].split()[1])
    for m in ids:
        if m not in (0,d):
            assert men[m]==sorted(ids,key=lambda w:m^w)
    assert any(men[m].index(w)+women[w].index(m)!=7 for m in ids for w in ids)
    stable=[p for p in permutations(ids) if all(women[w].index(m)>women[w].index(p.index(w))
             for m in ids for w in men[m][:men[m].index(p[m])])]
    assert len(stable)>=expected
    print(name,'path ideals',expected,'distinct stable bijections',len(stable))
    if len(stable)>268:
        print(json.dumps(dict(men=men,women=women,stable_matchings=stable),separators=(',',':')))
