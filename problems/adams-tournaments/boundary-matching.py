"""Check all upper thresholds of every matched boundary edge by exact recount."""
from itertools import combinations
from math import factorial
from pathlib import Path
from random import Random
from runpy import run_path

counter=run_path(str(Path(__file__).with_name("feedback-cycle-count.py")))
rng=Random(251)


def check(b,m,seed_mode):
    n=m+b
    rows=[0]*n
    for i,j in combinations(range(n),2):
        if j<m:
            forward=True
        elif i<m:
            x=j-m
            if i==x:forward=False
            elif i==m-b+x:forward=True
            else:forward=bool(rng.randrange(2)) if seed_mode else (i+j)%3==0
        else:
            forward=bool(rng.randrange(2))
        u,v=(i,j) if forward else (j,i)
        rows[u]|=1<<v
    marked=[(m+x,x) for x in range(b)]+[(m-b+x,m+x) for x in range(b)]
    L=m-2*b
    # C_b b^L (b+1)^d < (b-1)! (b+1)^L
    cb=sum(factorial(b-1)//factorial(j) for j in range(b))
    assert cb*b**L*(b+1)**(2*b)<factorial(b-1)*(b+1)**L
    base=1<<(3*factorial(b)*(b+1)**m).bit_length()
    def by_length(g):
        value=counter["count"](g,range(m,n),vertex_weight=base)
        result=[]
        for _ in range(n+1):
            value,digit=divmod(value,base)
            result.append(digit)
        assert value==0
        return result
    before=by_length(rows)
    assert sum(before)==counter["count"](rows,range(m,n))
    least=None
    for u,v in marked:
        assert rows[u]>>v&1
        after=by_length(counter["flip"](rows,u,v))
        margin=min(sum(before[j:])-sum(after[j:]) for j in range(3,n+1))
        assert margin>0
        least=margin if least is None else min(least,margin)
    print(b,m,n,len(marked),least)


if __name__=="__main__":
    for b,m in [(1,5),(2,18),(3,40),(4,75)]:
        check(b,m,True)
        check(b,m,False)

    # Packets (A,C) and (B). All ordinary vertices beat A, so only B,C
    # can start ordinary gaps. The whole-chain outgoing matching has rank two.
    m=32
    a,b,c=m,m+1,m+2
    rows=[0]*(m+3)
    for i,j in combinations(range(m),2):
        rows[i]|=1<<j
    for i in range(m):
        rows[i]|=1<<a
        for x,rep in ((c,0),(b,1)):
            beats=i==rep or (i<m-2 and rng.randrange(2))
            u,v=(x,i) if beats else (i,x)
            rows[u]|=1<<v
    rows[a]|=(1<<c)|(1<<b)
    rows[c]|=1<<b
    # The last two ordinary vertices beat all exceptions.
    assert 8*5*4**4*2**(m-4)<3**(m-4)
    base=1<<(18*4**m).bit_length()
    def spectrum(g):
        z=counter["count"](g,[a,b,c],vertex_weight=base)
        return [(z//base**i)%base for i in range(len(g)+1)]
    before=spectrum(rows)
    for x,p in ((c,0),(b,1)):
        after=spectrum(counter["flip"](rows,x,p))
        assert all(sum(before[j:])>sum(after[j:]) for j in range(3,len(rows)+1))
    print("outgoing matching rank",2,"exceptions",3,"thresholds checked",len(rows)-2)
