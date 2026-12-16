
"""Evaluate homogeneous secondary codes by substituting one large integer.

All coefficients are nonnegative. The width bound and pair checks rule out
carries. Independent of the two-variable coefficient convolution used to
construct the group profiles.
"""
from itertools import combinations,product,chain
from math import prod
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json


def code(k,shape,algebra,symbols,words):
    base=1<<1024
    cross,D=algebra
    def expression(key):
        t,c,d=D[key]
        return (t-(c-d)//2,(c-d)//2)
    def combine(x,y):
        z=[0]*(len(x)+len(y)-1)
        for a,c in enumerate(x):
            for b,d in enumerate(y):
                if c and d:z[a+b]+=c*d
        return tuple(z)
    def sumvec(seq):
        v=list(seq)
        n=max(map(len,v))
        return tuple(sum(p[i] for p in v if i<len(p)) for i in range(n))
    # First record a coefficient for the number of Q entries. Within
    # each such coefficient record the numbers of specified groups as digits.
    start={t:expression(t) for t in symbols['atoms']}
    second={t:start[s] for t,s in symbols['flip'].items()}
    layers={1:(start,cross)}
    binrows=symbols['binary']
    turn=symbols['flip']
    for m in range(2,max(shape)+1):
        prev,old=layers[m-1]
        prev={**prev,'*':(1,)}
        values={}
        mask=set()
        for a,r in binrows.items():
            values[a]=sumvec(combine(prev[t],second[u]) for t,u in r)
            for b,s in binrows.items():
                for x,y in product(r,s):
                    if x[0]+y[0] in old or turn[x[1]]+turn[y[1]] in cross:continue
                    if a==b:assert x==y
                    else:break
                else:
                    if a!=b:mask.add(a+b)
        layers[m]=(values,mask)
    for a,b in combinations(words,2):
        assert any(x+y in layers[n][1] for x,y,n in zip(a,b,shape,strict=True))
    vec=[0]*(sum(shape)+1)
    for r in words:
        term=(1,)
        for j,n in enumerate(shape):term=combine(term,layers[n][0][r[j]])
        for i,z in enumerate(term):vec[i]+=z
    assert 7**(5*k*sum(shape))<base
    coeff={}
    for i,q in enumerate(vec):
        if not q:continue
        d=0
        while q:
            q,v=divmod(q,base)
            if v:coeff.setdefault(i,{})[d]=v
            d+=1
        assert d<=k*sum(shape)+1
    return sum(shape),coeff


def policy(k,s,stage):
    # Separate transcription. Entries give the sizes of the four panels.
    if k==1:
        return (2,3,3,4) if stage==0 or s==(1,1) else (3,3,3,4)
    if k==2:
        return (1,2,2,2) if stage==0 or s!=(1,1) else (1,2,2,3)
    if k==3 or k==5 and s in {(5,1),(6,1)}:return (1,1,1,2)
    return (1,1,1,1)


def census(aux,frames,local):
    words=['ZVAB' if w=='NVAB' else w for w in aux['rowsets']['4']]
    patterns=sorted({(s[0],s[1][0]) for row in local for s in row if len(s)==2})
    assert len(patterns)==60 and all(t[1]==1 for t,k in patterns)
    made={}
    used={}
    for stage in (0,1):
        for s,k in patterns:
            shape=policy(k,s,stage)
            if (k,shape) not in made:
                vals,adj=frames[k]
                made[k,shape]=code(k,shape,(adj,vals),aux,words)
            used[stage,s,k]=made[k,shape]
    return used


def serial(profiles):
    rows=[]
    for (z,(i,j),k),(m,u) in profiles.items():
        for s,p in u.items():
            for d,t in p.items():rows.append((z,i,j,k,m,s,d,t))
    return sha256(json.dumps(sorted(rows)).encode()).hexdigest()
