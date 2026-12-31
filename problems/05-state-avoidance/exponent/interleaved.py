"""Exact arithmetic for interleaved predecessor descent."""
from collections import Counter
import json
from math import isqrt
from pathlib import Path
from random import Random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from mixed import cycles, affine_basis, stationarity
from certificate import apply_word, transform, compose, eligible
from sparse import paths


def potential(D,s,cap,z):
    def score(x):
        return min(x,s)+2*s-2*D//max(x,s)
    v=score(z)+3*s-score(max(cap-z,0))
    assert 0<=v<=6*s
    return v


def solve(rows,q):
    n=len(rows[0])
    C=cycles(rows[0])
    idx={x:i for i,c in enumerate(C) for x in c}
    assert q in idx
    core=idx[q]
    outside=max((i for i in range(len(C)) if i!=core),key=lambda i:len(C[i]))
    extra={x for x in idx if idx[x] not in (core,outside)}
    k=len(extra)
    d=len(C)-1
    assert k and d>=2
    p='a'*n
    proj=transform(rows,p)
    R=sorted(idx)
    h=n//k
    freq={x:(h if x in extra else 1) for x in R}
    U=Counter(affine_basis(rows,[int(x==q) for x in proj]))
    for group in C:
        v=paths(rows,group[0])
        for other in C:U[v[other[0]]]+=1
    start=sum(U.values())
    rq=paths(rows,q)
    for x in R:U[rq[x]]+=start*freq[x]
    N=sum(U.values())
    assert N<=3*n*start<=9*n**3
    D=3*n
    s=isqrt(D-1)+1
    P=[[0]*len(C) for _ in C]
    Q=[]
    for u,j in U.items():
        a=compose(transform(rows,u),proj)
        for x in R:P[idx[x]][idx[a[x]]]+=j
        Q.append((u+p,j,a))
    W=stationarity(P)
    assert max(W)<=(9*n**5)**d
    K=W[core]
    unit=W[outside]
    cap=min(K//unit,D)
    mult=Counter({0:1})
    for group in C:
        nxt=Counter()
        for t,z in mult.items():
            for i in range(len(group)):nxt[t+i]+=z
        mult=nxt
    blocks=[]
    total=N*sum(mult.values())
    touch=Counter()
    mean=Counter()
    for t,z in mult.items():
        v='a'*t
        f=transform(rows,v)
        for u,j,a in Q:
            g=compose(a,f)
            assert len(u+v)<=3*n
            touch[g[q]]+=z*j
            for x in R:mean[g[x]]+=z*j*W[idx[x]]
            blocks.append((u+v,g))
    assert all(D*touch[x]>=total*freq[x] and mean[x]==W[idx[x]]*total for x in R)
    def mass(T):
        return sum(W[idx[x]] for x in T)
    def budget(m):
        return potential(D,s,cap,m//unit)
    def step(T):
        m=mass(T)
        def choices():
            for v,g in blocks:
                S={x for x in R if g[x] in T}
                yield mass(S),len(v),v,S
        J,_,v,S=min(choices(),key=lambda a:a[:3])
        assert J<m
        t=sum(freq[x] for x in T)
        assert D*(K-J)>=(D+t)*(K-m)
        assert budget(J)<=budget(m)
        tag='start' if m==K else 'power' if t>=h else 'integer'
        if tag=='integer':
            assert not T&extra and m==unit*t and budget(J)<budget(m)
        return S,v,dict(kind=tag,mass=m,following=J,score=budget(m),after=budget(J),count=t)
    trace=[]
    T={q}
    suffix=''
    while T:
        T,v,rec=step(T)
        suffix=v+suffix
        trace.append(rec)
    word=p+suffix
    assert q not in apply_word(rows,word)
    z=sum(e['kind']=='power' for e in trace)
    assert (D+h)**z<=K*D**z
    assert len(trace)<=1+6*s+z
    count=Counter()
    if len(R)<=10:
        small=[x for x in R if idx[x]!=core]
        for mask in range(1,1<<len(small)):
            T={x for j,x in enumerate(small) if mask>>j&1}
            if mass(T)<K:
                S,_,u=step(T)
                count[u['kind']]+=1
                if not T&extra and S&extra:count['ordinary_to_extra']+=1
                if T&extra and S and not S&extra:count['extra_to_ordinary']+=1
    return dict(k=k,cycles=C,h=h,weights=W,word=word,trace=trace),count


def main():
    rng=Random(2984)
    data=[]
    stats=Counter()
    for n in range(5,11):
        for j in range(38):
            f=list(range(n));rng.shuffle(f)
            if j%3==0:f[rng.randrange(n)]=rng.randrange(n)
            rows=(tuple(f),tuple(rng.randrange(n) for _ in range(n)))
            C=cycles(f)
            if len(C)<3 or not eligible(rows):continue
            i=rng.randrange(len(C))
            q=rng.choice(C[i])
            r,counts=solve(rows,q)
            stats['tables']+=1
            if sum(map(len,C))<n:stats['tails']+=1
            stats.update(counts)
            data.append((len(r['trace']),rows,q,r))
    for rows,q in [
        (((0,2,1,4,5,6,3),(1,0,3,2,0,5,5)),0),
        (((0,2,3,1,5,6,7,4),(4,1,5,5,5,0,1,0)),0),
        ((tuple(i//3*3+(i+1)%3 for i in range(21))+(21,),
          (5,21,20,15,8,12,7,4,19,20,21,9,14,3,13,9,21,21,21,9,0,17)),21)]:
        assert eligible(rows)
        r,counts=solve(rows,q)
        stats.update(counts)
        stats['tables']+=1
        data.append((len(r['trace']),rows,q,r))
    numerics=0
    for D in range(2,80):
        s=isqrt(D-1)+1
        for i in range(120):
            c=rng.randrange(1,379)
            t=rng.randrange(1,D+1)
            K=rng.randrange(c*t+1,c*(D+12))
            m=t*c
            j=m-(t*(K-m)+D-1)//D
            if j<0:continue
            cap=min(D,K//c)
            assert potential(D,s,cap,j//c)<potential(D,s,cap,t)
            numerics+=1
    print(json.dumps(dict(counts=dict(stats),arithmetic=numerics,
                          longest=sorted(data,reverse=True,key=lambda t:t[0])[:3]),
                     sort_keys=True,indent=1))
if __name__=='__main__':
    assert __debug__
    main()
