"""Convert an improved path from fixed-xor-seven.txt to a direct stable-matching certificate."""
import json
from itertools import permutations
from pathlib import Path

here=Path(__file__).resolve().parent
records=[line.split() for line in (here/'fixed-xor-seven.txt').read_text().splitlines()
         if line.startswith('record ')]
ids=list(range(8))
if records:
    row=records[-1]
    target=int(row[1])
    path=[tuple(map(int,s)) for s in row[3:][::-1]]
else:
    target=268
    path=[tuple(i^j for i in ids) for j in ids]
men=[sorted(ids,key=lambda w: i^w) for i in ids]
men[0]=list(dict.fromkeys(p[0] for p in path))
men[0].extend(w for w in ids if w not in men[0])
women=[]
for w in ids:
    partners=list(dict.fromkeys(p.index(w) for p in path[::-1]))
    partners.extend(i for i in ids if i not in partners)
    women.append(partners)
assert all(sorted(r)==ids for r in men+women)
stable=[p for p in permutations(ids)
        if all(women[w].index(i)>women[w].index(p.index(w))
               for i in ids for w in men[i][:men[i].index(p[i])])]
assert len(stable)>=target
if records:
    print(json.dumps(dict(men=men,women=women,stable_matchings=stable),separators=(',',':')))
else:
    print('direct canonical lower bound',len(stable))
