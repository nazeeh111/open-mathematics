"""Expand each reversal-orbit census and topologically sort the nondecreasing arcs."""
from pathlib import Path
from collections import Counter

def group(n,v):
    if n==20:
        return 'A' if v<7 else str(v)
    return 'A' if v<9 else 'B' if v<14 else 'C' if v<21 else 'x'

def key(n,i,j):
    a,b=group(n,i),group(n,j)
    if n==20:return 'AA'+str((j-i)%7) if a==b else a+'->'+b
    if a!=b:return a+b
    if a=='A':return 'AA-same' if i//3==j//3 else 'AA-next'
    return a+a+str((j-i)%(5 if a=='B' else 7))

def audit(path):
    rows,degs,base,*lines=path.read_text().splitlines()
    g=list(map(int,rows.split()[1:])); n=len(g); x=n-1
    assert [r.bit_count() for r in g]==list(map(int,degs.split()[1:]))
    assert g[x].bit_count()==min(r.bit_count() for r in g)>0
    before=int(base.split()[1]);table={};expected={}
    for line in lines:
        name,m,i,j,after,delta=line.split();i,j=int(i),int(j)
        assert key(n,i,j)==name and int(after)-before==int(delta)
        table[name]=int(delta);expected[name]=int(m)
    ds={};weights=Counter()
    for i in range(n):
        assert not (g[i]>>i&1)
        for j in range(n):
            if i==j:continue
            assert ((g[i]>>j&1)^(g[j]>>i&1))==1
            if g[i]>>j&1:
                q=key(n,i,j);ds[i,j]=table[q];weights[q]+=1
    assert weights==expected
    incident=[v for e,v in ds.items() if x in e];assert len(incident)==x and min(incident)>=0
    vertices=set(range(n));order=[]
    while vertices:
        sources=sorted(i for i in vertices if not any(ds.get((j,i),-1)>=0 for j in vertices))
        if not sources:raise AssertionError('nondecreasing cycle')
        order.extend(sources);vertices.difference_update(sources)
    print('order',n,'total',before,'decreasing',sum(v<0 for v in ds.values()),'tied',sum(v==0 for v in ds.values()),
          'increasing',sum(v>0 for v in ds.values()),'min incident',min(incident),'max incident',max(incident))
    print('nondecreasing-arc topological order',*order)
    print('most negative',min((v,e)for e,v in ds.items()))

if __name__=='__main__':
    for f in ('min-pivot-search-20.txt','min-pivot-search-recount.txt'):audit(Path(__file__).with_name(f))
