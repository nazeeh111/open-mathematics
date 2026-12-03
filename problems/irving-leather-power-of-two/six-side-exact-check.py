"""Check the recorded single-side optima with explicit partner histories and event subsets."""
from itertools import combinations
from pathlib import Path
import sys
import runpy

here=Path(__file__).resolve().parent
file=Path(sys.argv[1]) if len(sys.argv)>1 else here/'six-side-exact.txt'
records=file.read_text().splitlines()
assert records[0].split()[:2]==['complete','1']
free=tuple(map(int,records[0].split()[-2:]))
cut_data=runpy.run_path(str(here/'rank-eleven-classes.py'))['cut_data']
for record in records[1:]:
    tokens=record.split()
    if tokens[0] not in ('cost','ranked') or int(tokens[5])<=0:continue
    q=int(tokens[1]) if tokens[0]=='ranked' else None
    cost,expected=int(tokens[3] if q is not None else tokens[1]),int(tokens[5])
    cycles=[(4,6),(5,7),(4,5),(6,7)]+[tuple(map(int,w)) for w in tokens[9:]]
    seen=[{m,m^1} for m in range(8)]
    for m in range(4):
        seen[m].update(w for w in range(4) if (m,w)!=free and m//2!=w//2)
    partners=list(range(8));supports=[];prereqs=[]
    for c in cycles:
        old=partners.copy();x=sum(1<<m for m in c); pred=0
        for j,other in enumerate(supports):
            if other&x:pred|=(1<<j)|prereqs[j]
        supports.append(x);prereqs.append(pred)
        for i,m in enumerate(c):
            w=old[c[(i+1)%len(c)]]
            assert w not in seen[m]
            partners[m]=w;seen[m].add(w)
    assert sum(map(len,cycles))==cost
    h=[0]*16
    for choice in range(1<<len(cycles)):
        if any(choice&(1<<j) and p&~choice for j,p in enumerate(prereqs)):continue
        units={m//2 for j,c in enumerate(cycles) if choice>>j&1 for m in c}
        for t in range(16):h[t]+=all((t>>u)&1 for u in units)
    pair=[h[(1<<i)|(1<<j)]-1 for i,j in combinations(range(4),2)]
    assert pair==[0,0,0,0,0,6]
    triples=[h[15^(1<<i)] for i in range(4)]
    assert h[15]+sum(triples)+sum(pair)-5==expected
    if q is not None:
        _,rank=cut_data([(0,1),(2,3),(4,5),(6,7)]+cycles)
        assert rank==q
    print('cost',cost,'full',h[15],'triples',*triples,'score',expected,*(['rank',q] if q is not None else []))
