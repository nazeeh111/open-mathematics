"""Test the packet exchanges, the product Latin tables and the residue equations."""

from collections import Counter
from itertools import combinations
from math import gcd
from random import Random

from groups import perfect
from shifts import distance
from switches import latin


def assign(packets, counts, sizes, dest):
    d = len(packets)
    if not d:
        assert all(not any(row) for row in counts)
        return
    m = sum(sizes)
    assert all(sum(row) == d for row in counts)
    colors = [j for j,r in enumerate(sizes) for _ in range(r)]
    graph = [Counter() for _ in range(m)]
    right = 0
    for j, r in enumerate(sizes):
        i = 0
        for row in range(m):
            for _ in range(counts[row][j]):
                graph[row][right+i//d] += 1
                i += 1
        assert i == d*r
        right += r
    for packet in packets:
        for row, v in enumerate(perfect(graph)):
            dest[colors[v]][row].update(packet)
    assert not any(graph)


def packets(m, sizes, gap, q):
    # Ranks themselves are numbered 0 through m-1 for both parities.
    slots = [j for j,r in enumerate(sizes) for _ in range(r)]
    assert len(slots)==m
    mid=m//2
    triples=[]
    if m%2:
        triples.append((mid-1,mid,mid+1))
        u=(m-1)//12
        for i in range(1,u+1):
            for e in (-1,1):
                triples.append(tuple(mid+e*t for t in [u+i,3*u+i,-4*u-2*i]))
    free=set(range(m))-set(y for t in triples for y in t)
    tags=sorted({d for d in gap if d})
    quad=[]
    for j in range(q):
        d=tags[j%len(tags)]
        x=next(x for x in sorted(free) if x>=mid and x+d in free)
        t=(x,x+d,m-1-x,m-1-x-d)
        assert len(set(t))==4
        free.difference_update(t)
        quad.append(t)
    pairs=[(x,m-1-x) for x in sorted(free) if x<mid]
    dest=[[set() for _ in range(m)] for _ in sizes]
    for j,t in enumerate(quad):
        for row in range(m):
            dest[slots[(row+j*m//q)%m]][row].update(t)
    ys=[[] for _ in range(m)]
    xs=[[] for _ in range(m)]
    start=0
    for j,r in enumerate(sizes):
        z=r*len(triples)//m
        z-=(z-r)%2
        cnt=(r*len(triples)-m*z)//2
        for row in range(m):
            y=z+2*((row-start)%m<cnt)
            x=(r-3*y-len(dest[j][row]))//2
            assert x>=0 and y>=0
            xs[row].append(x)
            ys[row].append(y)
        start+=cnt
    assign(pairs,xs,sizes,dest)
    assign(triples,ys,sizes,dest)
    for row in range(m):
        assert set.union(*(v[row] for v in dest))==set(range(m))
        for j,r in enumerate(sizes):
            s=dest[j][row]
            assert len(s)==r and 2*sum(s)==r*(m-1)
            if gap[j]:
                assert any(x+gap[j] in s for x in s)
    return dest


def factor(rows,r):
    graph=[Counter(sorted(s)) for s in rows]
    out=[perfect(graph) for _ in range(r)]
    assert not any(graph)
    return out


def block(p,m,r,d,sets):
    ordinary=factor(sets,r)
    b=p[0]
    assert p[1]==b+1
    low=[x.copy() for x in sets]
    high=[{m+v for v in x} for x in sets]
    for a,x in enumerate(sets):
        v=min(v for v in x if v+d in x)
        z=v+d+m
        low[a].remove(v)
        low[a].add(z)
        high[a].remove(z)
        high[a].add(v)
        assert sum(low[a])-sum(x)==m+d
    joined=factor(low+high,r)
    out=[]
    for u,v in zip(ordinary,joined):
        out.append([[(m*b+v[a+(k-b)*m] if k in (b,b+1) else k*m+u[a])
                    for a in range(m)] for k in range(len(p))])
    return out


def diff(p,s):
    def a(j):
        return int(p[j%len(p)]<p[0])
    return a(s)-a(1-s)-a(1+s)+a(-s)


def actual(m,sizes,q,t,rng):
    gaps=[1,0]
    sets=packets(m,sizes,gaps,q)
    seq=list(range(2,t))
    rng.shuffle(seq)
    b=t//2-1
    p=[0]*t
    for i,x in enumerate(seq[:b]+[0,1]+seq[b:]):
        p[x]=i
    alt=[0]*t
    for i,x in enumerate(seq[b:]+[0,1]+seq[:b]):
        alt[x]=i
    ps=[p,alt]
    pos=[[] for _ in range(m*t)]
    for j,p0 in enumerate(ps):
        for a in block(p0,m,sizes[j],gaps[j],sets[j]):
            for y in range(t):
                for row,vec in enumerate(pos):
                    i,u=divmod(row,m)
                    vec.append(a[p0[(i+y)%t]][u])
    latin(pos)
    for i,j in combinations(range(t),2):
        s=j-i
        if s in (1,t-1):
            continue
        assert diff(p,s)==-diff(alt,s)
        expected=sum(r*m*distance(f,s) for f,r in zip(ps,sizes))+2*diff(p,s)
        for row in pos[i*m:(i+1)*m]:
            for other in pos[j*m:(j+1)*m]:
                assert sum(abs(x-y) for x,y in zip(row,other))==expected
    print("Latin product and every controlled pair checked at", m*t,flush=True)


def residue(t,m,rng):
    mod=gcd(2,m)*m
    last=(t-1)//2
    want=[0,0]+[rng.randrange(t*t*m*m//3) for _ in range(2,last+1)]
    target=want+[0]
    for j in range(last-1,1,-1):
        target[j]=(target[j]+target[j+1])%mod
    a=[rng.randrange(mod) for _ in range(last+1)]
    b=[(v-w)%mod for v,w in zip(a,target)]
    got=[0]*(last+1)
    for k in range(mod.bit_length()):
        bits=[0]*t
        for j in range(2,last+1):
            bits[j]=(a[j]>>k)&1
            bits[1-j]=(b[j]>>k)&1
        low=[i for i in range(2,t) if bits[i]]
        high=[i for i in range(2,t) if not bits[i]]
        p=[0]*t
        for z,u in enumerate(low+[0,1]+high):
            p[u]=z
        for j in range(2,last+1):
            got[j]+=(1<<k)*diff(p,j)
    assert all((u-v)%mod==0 for u,v in zip(got,want))


if __name__=='__main__':
    rng=Random(200611)
    actual(22,[10,12],3,10,rng)
    actual(49,[23,26],3,7,rng)
    for t in range(5,99):
        for m in (17,22,97,200,404,12345):
            residue(t,m,rng)
    print("564 odd and even modular target checks passed")
