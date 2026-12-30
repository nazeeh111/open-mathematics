"""Finite independent checks of geometry, the corner formula and arithmetic.

Every loop over uncompressed cells or tuples is intentionally restricted to
small examples. This script forms no part of the polynomial certificate reader.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

import corner_grids as cg


def family(P,Q,a,d,e):
    """Original dimensions, four-grid optimum, unrestricted optimum, eight grids."""
    if not all(type(z) is int for z in (P,Q,a,d,e)) or not (P>=2 and Q>=2 and 1<=d<a and 1<=e<a):
        raise ValueError("expected P,Q>=2 and 1<=d,e<a")
    b=a+1
    period=a*b
    W,H=P*period+d,Q*period+e
    best=W*H//period
    grids=[]
    for x,y,U,V,across in ((0,0,period+d,period,True),
                            (period+d,0,(P-1)*period,period+e,False),
                            (period,period+e,(P-1)*period+d,(Q-1)*period,True),
                            (0,period,period,(Q-1)*period+e,False)):
        if across:
            c=(U-d*b)//a
            grids.append((x,y,a,b,c,V//b))
            grids.append((x+c*a,y,b,a,d,V//a))
        else:
            r=(V-e*b)//a
            grids.append((x,y,b,a,U//b,r))
            grids.append((x,y+r*a,a,b,U//a,e))
    d,e=sorted((d,e))
    J,K=(-2*d)%a,(-2*e)%a
    Z,rem=divmod(e*J+d*K+b*J*K,a)
    assert not rem
    if 2*e<=a:
        loss=min(Z,d)
    elif 2*d<=a:
        loss=min(Z,d,e-d)
    else:
        loss=min(Z,2*d-e,d+e-a-1)
    return W,H,a,b,best-loss,best,tuple(grids)


def _boxes(W,H,a,b,n,gs):
    """Direct physical check, allowing the eight-grid reference construction."""
    regions=[]
    total=0
    for x,y,u,v,c,r in gs:
        assert {u,v}=={a,b} and min(x,y)>=0 and min(c,r)>0
        assert x+c*u<=W and y+r*v<=H
        regions.append((x,y,x+c*u,y+r*v))
        total+=c*r
    for (x,y,X,Y),(l,s,L,S) in combinations(regions,2):
        assert x>=L or X<=l or y>=S or Y<=s
    assert total==n


def _literal(W,H,a,b):
    """Maximize directly over arbitrary integral grid origins by weighted cliques."""
    upper=W*H//(a*b)
    all_grids=set()
    for u,v in ((a,b),(b,a)):
        for x in range(W):
            for y in range(H):
                for width in range(u,W-x+1,u):
                    for height in range(v,H-y+1,v):
                        row=((1<<width)-1)<<(W*y+x)
                        mask=sum(row<<(j*W) for j in range(height))
                        all_grids.add((width*height//(a*b),mask))
    slots=sorted(all_grids,reverse=True)
    after=[]
    for i,(_,mask) in enumerate(slots):
        after.append(sum(1<<j for j,(_,other) in enumerate(slots)
                         if j>i and not mask&other))
    best=0

    def choose(count,room,available):
        nonlocal best
        while available and best<upper:
            bit=available&-available
            i=bit.bit_length()-1
            add=slots[i][0]
            if count+room*add<=best:
                return
            available^=bit
            best=max(best,count+add)
            if room>1:
                choose(count+add,room-1,available&after[i])
    choose(0,4,(1<<len(slots))-1)
    return best


def _dense(W,H,a,b):
    """Test every corner count quadruple in both orientations."""
    for u,v in ((a,b),(b,a)):
        cols=[((W-v*i)//u,i,j,(W-v*j)//u)
              for i in range(W//v+1) for j in range(W//v+1-i)]
        rows=[(s,(H-v*t)//u,(H-v*s)//u,t)
              for s in range(H//v+1) for t in range(H//v+1-s)]
        best=max(l*s+x*q+y*p+r*t for l,x,y,r in cols for s,q,p,t in rows)
        yield len(cols)*len(rows),best


def _graphs(rng,totals):
    for _ in range(2500):
        m=rng.randint(1,100)
        a=rng.randint(-233,233)
        b=rng.randint(-233,233)
        lo=rng.randint(-75,75)
        hi=lo+rng.randint(0,32)
        cap=rng.randrange(m)
        res=lambda x:(a*x+b)%m
        legal=[i for i in range(lo,hi+1) if res(i)<=cap]
        vertices=set()
        for order in (legal,legal[::-1]):
            hull=[]
            for i in order:
                while len(hull)>=2:
                    u,v=hull[-2:]
                    if (v-u)*(res(i)-res(u))>(i-u)*(res(v)-res(u)):
                        break
                    hull.pop()
                hull.append(i)
            vertices.update(hull)
        actual=set(cg._support(lo,hi,a,b,m,cap))
        assert vertices<=actual<=set(legal)
        totals['residue hulls']+=1

        le=rng.choice((True,False))
        k=rng.randint(2*lo-2,2*hi+2)
        pairs=cg._pairs(lo,hi,a,b,m,k,le)
        p,q=(rng.randint(0,51) for _ in range(2))
        r,s=(-a*w//m+rng.randint(-3,3) for w in (p,q))
        def score(x,y):
            return r*x+s*y+p*((a*x+b)//m)+q*((a*y+b)//m)
        domain={(x,y) for x,y in product(range(lo,hi+1),repeat=2)
                if (x+y<=k if le else x+y>=k)}
        assert set(pairs)<=domain
        assert max((score(*t) for t in pairs),default=None)==max((score(*t) for t in domain),default=None)
        totals['pair objectives']+=1


def main():
    totals=Counter()
    rng=Random(13031)
    _graphs(rng,totals)
    print('Arithmetic',dict(totals),flush=True)
    for a,b in ((2,3),(2,5),(3,4),(3,5),(4,5),(4,7)):
        for W in range(a,13):
            for H in range(W,13):
                best,gs=cg.solve(W,H,a,b)
                assert _literal(W,H,a,b)==best
                _boxes(W,H,a,b,best,gs)
                totals['unrestricted locations']+=1
    for case in ((1189,841,37,26),(41,41,4,5),(11,11,2,3)):
        first,second=_dense(*case)
        assert max(first[1],second[1])==cg.solve(*case)[0]
        if case[0]==1189:
            assert first[1]==second[1]==1036
        totals['count quadruples']+=first[0]+second[0]
        print('All counts',case,first,second,flush=True)
    print('Physical',dict(totals),flush=True)

    def check(P,Q,a,d,e):
        W,H,u,v,n4,n8,gs=family(P,Q,a,d,e)
        _boxes(W,H,u,v,n8,gs)
        count,boxes=cg.solve(W,H,u,v)
        assert count==n4
        _boxes(W,H,u,v,n4,boxes)
        assert n8-n4>=0
        totals['formula cases']+=1
        totals['nonzero gap']+=int(n4<n8)
        totals['max bits']=max(totals['max bits'],n4.bit_length())
        for m,t in ((W,u),(W,v),(H,u),(H,v)):
            assert len(cg._counts(m,t,u+v-t))<=14

    for a in range(2,29):
        for d in range(1,a):
            for e in range(d,a):
                check(2,3,a,d,e)
    for bits in (30,79,141,509,821):
        a=2**bits
        for d,e in ((a//3,a//4),(a//2,a//2),(a//2,a-1),(a-1,a-1)):
            check(a,a*a,a,d,e)
    print('Complete',dict(totals))


if __name__=='__main__':
    main()

