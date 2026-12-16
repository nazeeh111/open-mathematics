#!/usr/bin/env python3
"""Original-lag, signed-matrix, tiling and finite-list controls for the accompanying paper."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
from subprocess import check_output
import sys

def ac(row):
    return tuple(sum(a*b for a,b in zip(row,row[j:])) for j in range(1,len(row)))

def golay(x,y):
    return len(x)==len(y)>0 and all(abs(a)==1 for a in x+y) and ac(x)==tuple(-i for i in ac(y))

def genuine(n):
    classes=defaultdict(list)
    for tail in product((1,-1),repeat=n-1):
        x=(1,)+tail
        classes[ac(x)].append(x)
    for r,rows in classes.items():
        for x in rows:
            for y in classes.get(tuple(-i for i in r),()):
                yield x,y

def extract(x,y):
    assert golay(x,y)
    n=len(x)
    assert x[0]==y[0]==1
    if n>1:
        assert all(x[i]*y[i]==-x[-1-i]*y[-1-i] for i in range(n))
    a=[Q(i+j,2) for i,j in zip(x,y)]
    b=[Q(i-j,2) for i,j in zip(x,y)]
    ts=[]
    for size in range(n,1,-1):
        assert len(a)==len(b)==size and a[0]==1 and b[0]==0 and a[-1]==0
        t=b[1]
        assert t.denominator%3
        den=1+t*t
        a,b=([ (u+t*v)/den for u,v in zip(a[:-1],b[1:]) ],
             [ (v-t*u)/den for u,v in zip(a[:-1],b[1:]) ])
        ts.append(t)
    assert a==[1] and b==[0] and prod(1+t*t for t in ts)==n
    if ts:
        assert ts[-1]==(x[-1]-y[-1])//2
    stages=[(i+1,(t.numerator*t.denominator)%3) for i,t in enumerate(ts) if t.numerator%3]
    s=len(stages)
    assert n<=2**s and (n-(-1)**s)%3==0
    k=sum(bool(t) for t in ts)
    r=sum(abs(t) not in (0,1) for t in ts)
    rho=Q(n,2**k)
    assert (r==0 and rho==1) or (r==1 and rho==Q(5,8)) or (r>=2 and rho<Q(5,8))
    ds=tuple(i-(stages[j-1][0] if j else 0) for j,(i,v) in enumerate(stages))
    es=tuple(1 if v==1 else -1 for i,v in stages)
    if s:
        assert sum(ds)==n-1 and all(d>0 for d in ds)
        u=signed(ds,es[:-1])
        assert one_per_site(u)
        assert recover(u,es[-1])==(x,y)
    return ds,es,r,k

def signed(ds,es):
    # Ordinary integer polynomial matrix multiplication in coefficient form.
    v=[(1,0,0,1)]
    for i,d in enumerate(ds):
        z=(0,0,0,0)
        tmp=[]
        for (a,_,c,_),(_,b,_,f) in zip(v+[z]*d,[z]*d+v):
            if i<len(es):
                t=es[i]
                tmp.append((a+t*b,b-t*a,c+t*f,f-t*c))
            else:
                tmp.append((a,b,c,f))
        v=tmp
    return v

def one_per_site(u):
    return all(sum(i%3!=0 for i in row)==1 for row in u)

def lift(x):
    return (x+1)%3-1

def recover(u,last):
    col=[(lift(a+last*b),lift(c+last*f)) for a,b,c,f in u]
    return tuple(a+b for a,b in col),tuple(a-b for a,b in col)

def keyfactor(ds,es):
    es=es[:-1]  # The terminal sign was removed to form U.
    if ds[0]>ds[-1]:
        ds=ds[::-1]
        es=tuple(-i for i in es[::-1])
    assert ds[0]<ds[-1]
    ell=sum(int(a==b)<<i for i,(a,b) in enumerate(zip(es,es[1:])))
    return ds,ell

def inverse(ds,ell):
    es=[1]
    for j in range(len(ds)-2):
        es.append(es[-1] if (ell>>j)&1 else -es[-1])
    return signed(ds,es)

def direct(n,s):
    out=set()
    tested=0
    for cuts in combinations(range(1,n-1),s-1):
        edges=(0,)+cuts+(n-1,)
        ds=tuple(b-a for a,b in zip(edges,edges[1:]))
        for suffix in product((1,-1),repeat=s-2):
            es=(1,)+suffix
            tested+=1
            if one_per_site(signed(ds,es)):
                assert ds[0]!=ds[-1]
                out.add(keyfactor(ds,es+(1,)))
    return out,tested

def source(s,ns):
    out={}
    rows=check_output([str(Path(sys.argv[1]).resolve()),str(s),*map(str,ns)],text=True)
    hits=[]
    for line in rows.splitlines():
        tag,*nums=line.split()
        data=list(map(int,nums))
        if tag=='hit':
            a,b,*w,ell=data
            hits.append(((a,*w,b),ell))
        elif tag=='end':
            n,rs,lists,pairs,single,affine,with_order,labeled,canonical,good=data
            assert rs==s and len(hits)==len(set(hits))==good
            out[n]=set(hits)
            print('source',line)
            hits=[]
        else:
            raise AssertionError(line)
    assert not hits and set(out)==set(ns)
    return out

def allowed():
    family={2**a*10**b*26**c for a in range(10) for b in range(3) for c in range(2)}
    def blocked(n):
        d=2
        while d<=n:
            if n%d==0 and d%4==3:
                return True
            while n%d==0:
                n//=d
            d+=1
        return False
    actual={s:[n for n in range(170,2**s+1,2) if n not in family and
               (n-(-1)**s)%3==0 and not blocked(n)] for s in (8,9)}
    print('range',actual)
    assert actual=={8:[178,202,226,232,244,250],
        9:[170,194,212,218,272,290,296,314,338,356,362,386,404,410,452,458,464,482,488,500]}
    cases=[(r,p) for r in range(2,10) for p in range(r-1) if 4*comb(r,p)>2**r]
    print('density',cases)
    assert min(Q(5**r,2**(3*r-2*p)) for r,p in cases)==Q(125,128)
    assert all(5*p>r for r,p in cases)
    assert max(comb(9,p) for p in range(10))==126

def product_pair(p,q):
    x,y=p
    v,w=q
    a=tuple((i+j)//2 for i,j in zip(x,y))
    b=tuple((i-j)//2 for i,j in zip(x,y))
    # Multiply the complementary matrices and unpack their first column.
    v,w=tuple((i+j)//2 for i,j in zip(v,w)),tuple((i-j)//2 for i,j in zip(v,w))
    xx=tuple(i*l-j*r for l,r in zip(v,w) for i,j in zip(a,b[::-1]))
    yy=tuple(i*l+j*r for l,r in zip(v,w) for i,j in zip(b,a[::-1]))
    return tuple(i+j for i,j in zip(xx,yy)),tuple(i-j for i,j in zip(xx,yy))

def matrix_from_pair(x,y):
    c=[(i+j)//2 for i,j in zip(x,y)]
    e=[(i-j)//2 for i,j in zip(x,y)]
    t=e[-1]
    out=[]
    for a,b,c0,d0 in zip(c,e,e[::-1],c[::-1]):
        out.append(((a+t*c0)//2,(a*t-c0)//2,(b-t*d0)//2,(b*t+d0)//2))
    assert all(sum(abs(i) for i in row)==1 for row in out)
    return out

def rank(rows,p):
    basis={}
    for row in rows:
        r=[a%p for a in row]
        for j in range(len(r)):
            if not r[j]:
                continue
            if j not in basis:
                basis[j]=[i*pow(r[j],-1,p)%p for i in r]
                break
            r=[(a-r[j]*b)%p for a,b in zip(r,basis[j])]
    return len(basis)

def tiles(n,factor=1):
    # Retain every mixed-radix tiling with at least two digits.
    if n==1:
        yield (0,),(0,)
    for k in range(2,n+1):
        if n%k: continue
        dig=tuple(i*factor for i in range(k))
        for a,b in tiles(n//k,k*factor):
            yield tuple(sorted(x+y for x in a for y in dig)),b
            yield a,tuple(sorted(x+y for x in b for y in dig))

def rank_controls(pair):
    n=len(pair[0])
    u=matrix_from_pair(*pair)
    count=Counter()
    for a,b in set(tiles(n)):
        if min(len(a),len(b))<2: continue
        assert sorted(i+j for i in a for j in b)==list(range(n))
        rows=[[u[i+j][2*ir+ic] for j in b for ic in range(2)] for i in a for ir in range(2)]
        for p in (3,5,7,13):
            r=rank(rows,p)
            assert r>=2
            assert r!=3
            if r==2:
                assert len(a)%2==len(b)%2==0
                assert len(a) in {2,4,8,10,16,20,26,32,40,52}
                assert len(b) in {2,4,8,10,16,20,26,32,40,52}
                count[(len(a),len(b),p)]+=1
    return sum(count.values()), sorted(set((a,b) for a,b,p in count))

def main():
    if not __debug__ or len(sys.argv)!=2:
        raise ValueError("python3 controls.py /path/to/compiled/paths")
    allowed()
    by={}
    for s in range(3,8):
        ns=[n for n in range(4,17,2) if n<=2**s and (s<=5 or n<=12)]
        if s==7: ns.append(26)
        for n,hits in source(s,ns).items():
            by[n,s]=hits
            if n!=26:
                brute,tries=direct(n,s)
                assert hits==brute, (n,s,hits^brute)
                print('exact ordered direct test',n,s,'matrices',tries,'hits',len(hits))
            true=0
            for ds,ell in hits:
                u=inverse(ds,ell)
                assert one_per_site(u)
                true+=golay(*recover(u,1))
            if hits: print('genuine lifts among representatives',n,s,true,len(hits))
    samples={}
    for n in (1,2,3,4,5,6,7,8,9,10,11,12,16):
        groups=Counter()
        for x,y in genuine(n):
            samples.setdefault(n,(x,y))
            ds,es,r,k=extract(x,y)
            s=len(ds)
            groups[(s,r,k)]+=1
            if s>=3:
                assert keyfactor(ds,es) in by[n,s]
        print('all normalized binary pairs',n,dict(groups))
    # A positive control obtained directly from high integer lags. The
    # modular representatives at s=7 need not lift to actual binary pairs.
    samples[26]=tuple(tuple(1 if a=='+' else -1 for a in row)
                      for row in ("+++--+++-+--+-+-+--++-++++","++++-++--+-+++++-+---++---"))
    ds,es,r,k=extract(*samples[26])
    print('direct binary input at 26',len(ds),r,k,'delays',ds)
    if (26,len(ds)) in by:
        assert keyfactor(ds,es) in by[26,len(ds)]
    for a,b in [(2,10),(4,10),(10,10),(2,26)]:
        pair=product_pair(samples[a],samples[b])
        assert golay(*pair)
        if pair[1][0]==-1:
            pair=pair[0],tuple(-i for i in pair[1])
        ds,es,r,k=extract(*pair)
        print('binary product',a,b,'s r k',len(ds),r,k,'rho',Q(a*b,2**k))
        samples[a*b]=pair
    for n,pair in sorted(samples.items()):
        if n>=2: print('rank-two instances',n,rank_controls(pair))
    print('controls passed')
if __name__=='__main__':
    main()
