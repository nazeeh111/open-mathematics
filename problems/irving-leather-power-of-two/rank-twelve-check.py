"""Independently enumerate normalized rankings, stable bijections, and swap cuts."""
from itertools import combinations, permutations
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
ids=list(range(8))

def cycle(mask):
    return [m for m in ids if mask & (1<<m)]

def decode(code):
    for n in range(2,9):
        if code//(8**n)==n:
            q=code; rev=[]
            for _ in range(n):
                rev.append(q%8);q//=8
            assert len(set(rev))==n
            return rev[::-1]
    raise ValueError(code)

def inspect(record):
    lines=(here/record).read_text().splitlines()
    fields=next(s for s in lines if s.startswith('complete ')).split()
    assert fields[1]=='1'
    expected=int(fields[fields.index('maximum')+1])
    last=lines[-1].split()
    exact_rank = None
    if lines[0].startswith('cut_rank '):
        _, r, _, b = lines[0].split()
        exact_rank, expected = int(r), int(b)
        last = next(l.split() for l in lines if l.startswith('exact_cycles '))
    moves=[cycle(x) if last[0]=='witness' else decode(x) for x in map(int,last[1:])]
    p=ids.copy();men=[[m] for m in ids];women=[[w] for w in ids]
    supports=[];past=[]
    for t,c in enumerate(moves):
        x=sum(1<<m for m in c)
        old=p.copy()
        for i,m in enumerate(c):
            w=old[c[(i+1)%len(c)]]
            assert w not in men[m]
            p[m]=w;men[m].append(w);women[w].append(m)
        prior=1<<t
        for j,y in enumerate(supports):
            if x&y:
                prior|=past[j]
        supports.append(x);past.append(prior)
    for m in ids:
        men[m].extend(w for w in ids if w not in men[m])
        women[m].reverse()
        women[m].extend(i for i in ids if i not in women[m])
    assert all(sorted(r)==ids for r in men+women)
    stable=[a for a in permutations(ids)
            if all(women[w].index(m)>women[w].index(a.index(w))
                   for m in ids for w in men[m][:men[m].index(a[m])])]
    assert len(stable)==len(set(stable))==expected
    heads=[]
    for indices in combinations(range(len(moves)),4):
        if any(len(moves[i])!=2 for i in indices):continue
        if any((past[b]>>a)&1 for a,b in combinations(indices,2)):continue
        head=0
        for i in indices:head|=past[i]^(1<<i)
        heads.append(head)
    assert len(set(heads))==len(heads)
    heads.sort(key=int.bit_count)
    depths=[]
    for i,h in enumerate(heads):
        depths.append(max([0]+[depths[j]+1 for j in range(i) if heads[j]&~h==0]))
    if exact_rank is not None:
        assert max(depths) == exact_rank
    print(record,'direct_stable',len(stable),'swap_cuts',len(heads),'cut_rank',max(depths))
    if expected>268:
        import json
        print(json.dumps(dict(men=men,women=women,stable_matchings=stable)))
if __name__=='__main__':
    for name in sys.argv[1:] or ['rank-twelve.txt','rank-eleven.txt']:
        inspect(name)
