"""Independent finite checks of the central-position exclusion.

Use Python 3.10 or newer. The previous long-run schedule is imported
for comparisons only. Use --standalone to skip those comparisons.
"""
from collections import Counter
from dataclasses import replace
from itertools import product
from json import loads
from math import gcd
from pathlib import Path
from random import Random
from sys import argv

from central_hits import bounds, decide, verify, grids26, long_schedule, _floors, _minimum


def sample_arithmetic(stats):
    for a in range(2,57):
        for b in range(1,a):
            for n in (1,a//2,a-1):
                for c in (-2*a,-1,0,2,a+1):
                    assert _floors(n,a,b,c)==sum((b*i+c)//a for i in range(n))
                    stats['floor_sums']+=1
                if gcd(a,b)==1:
                    for s in (-1,1):
                        assert _minimum(s*b,a,n)==min((i*s*b%a,i) for i in range(1,n+1))
                        stats['modular_minima']+=1


def check_grids(W,H,a,b,n,grids):
    areas=0
    active=[]
    for x,y,w,h,c,r in grids:
        assert min(c,r)>0 and (w,h) in ((a,b),(b,a))
        X,Y=x+c*w,y+r*h
        assert 0<=x<X<=W and 0<=y<Y<=H
        assert all(X<=l or x>=right or Y<=bottom or y>=top
                   for l,bottom,right,top in active)
        active.append((x,y,X,Y))
        areas+=(X-x)*(Y-y)
    assert areas==a*b*n


def short_boards(stats):
    record=loads(Path(__file__).with_name('board-26.json').read_text())
    for d,Q in product((3,4,5,1444,2**1024),(128,147,104256814,14+19*2**2048)):
        a,b=19,19*d+2
        W,H=Q*b-30,15*b-7
        n,waste=divmod(W*H,a*b)
        assert waste==210+5*b
        for flip in (False,True):
            X,Y=(H,W) if flip else (W,H)
            for g in (1,3):
                original=(X*g+g-1,Y*g,b*g,a*g)
                p=bounds(*original)
                assert p.exact and p.transpose==flip and p.upper==n-1
                assert verify(*original,n-1,p) and not verify(*original,n,p)
                assert decide(*original,n-1) and decide(*original,n) is False
                assert not verify(*original,n-1,object.__new__(type(p)))
                assert not verify(*original,n-1,replace(p,beta=True))
                assert not verify(*original,n-1,replace(p,Q=Q+1))
                boxes=grids26(*original)
                assert len(boxes)==26
                check_grids(X,Y,a,b,n-1,boxes)
                if [X,Y,a,b,n]==record['board']:
                    assert [list(box) for box in boxes]==record['grids']
                    stats['numerical_replays']+=1
                stats['compact_boxes']+=len(boxes)
                stats['compact_layouts']+=1
    assert stats['numerical_replays']==2
    assert bounds(30,30,1,1) is None
    assert decide(30,30,1,1,899) is None
    p=bounds(14*59-30,15*59-7,19,59)
    assert not p.exact and decide(p.W,p.H,p.a,p.b,p.upper) is None
    assert decide(p.W,p.H,p.a,p.b,p.upper+1) is False
    for x in (False,1.5,None,0,-3):
        try:
            decide(30,30,1,1,x)
        except ValueError:
            stats['invalid_numbers']+=1
        else:
            raise AssertionError


def model(t):
    k=t
    z=4*t**4+1
    tau=t
    L=t*t+1
    a=z*L+k*tau
    b=4*a**3+((t-1)*a+L)//t
    beta=q=t*t
    F=q*L-tau
    D=a+t*L+t
    m=z+q*k
    E=t**3+t-1
    H=(beta+m)*b-F
    Q0=800*a**4+1
    Q=Q0+((E+D*(beta+m))*pow(H,-1,a)-Q0)%a
    W=Q*b-D
    assert gcd(a,b)==gcd(a,H)==1
    n,loss=divmod(W*H,a*b)
    assert loss==D*F+b*E
    return W,H,a,b,n


def algebra(p,stats):
    a,b=p.a,p.b
    k,z,L,tau,q,beta,w,s=p.k,p.z,p.L,p.tau,p.q,p.beta,p.w,p.s
    M=a-k*(w*L+s)
    P=M//k
    c=z-beta
    E=p.E
    alpha=((z+q*k)*b-p.F)//a
    assert p.H==alpha*a+beta*b
    assert (k*b)%a==L and (-z*b)%a==tau
    assert k*((z*b+tau)//a)-z*((k*b-L)//a)==1
    assert 0<alpha<b and z+q*k<=a
    assert E+1<a and P>E-2*tau
    assert c>k*((E-tau)//L)
    assert p.D+p.F+p.E<b
    if a<2000:
        assert (L,k)==min((i*b%a,i) for i in range(1,beta+1))
        assert (tau,z)==min((-i*b%a,i) for i in range(1,z+q*k))
        single=lambda i: i*tau+min((i*b-p.D)%a,(p.D-i*b)%a)
        assert single(k*w)==min(single(j) for j in range(1,a+1))==E+1
        for j in range(1,k*w):
            assert single(j)>E
        stats['enumerated_weights']+=a
    if E<=60:
        for u in range((E-tau)//L+1):
            for v in range(1,(E-u*L)//tau+1):
                lam=E-u*L-v*tau
                f=c-k*min(u*v,q*(v-1)+u)
                assert f>0 and v<=w*k
                if v>1 and u<q:
                    assert f*(P-lam)>k*(q-u)*M
                for winding in range(1,v+1):
                    threshold=M+L*winding
                    assert threshold-a < -k*lam
                    assert k*lam<threshold
                    assert threshold%a==(k*(winding*b-p.D))%a
                    stats['windings']+=1
                stats['excess_splits']+=1
    stats['plans']+=1


def variable(stats,standalone):
    for t in (6,7,8,9,13,20,31,128,2**16,2**120,2**384):
        W,H,a,b,n=model(t)
        p=bounds(W,H,a,b)
        assert p.exact and p.k==p.tau==p.w==p.s==t and p.upper==n-1
        assert not decide(W,H,a,b,n) and decide(W,H,a,b,n-1)
        algebra(p,stats)
        if not standalone:
            from gap_return import gap_plan
            previous=gap_plan(W,H,a,b)
            assert previous.upper==n and previous.lower==n-1
            assert previous.move.cost==p.E+1
            assert previous.steps.cutoff(previous.board)<=4*t*t+t
            query(W,H,a,b,n-1,stats)
        stats['variable_cases']+=1
    print('Largest t uses',t.bit_length(),'bits and gives',n.bit_length(),'count bits.',flush=True)


def query(W,H,a,b,N,stats):
    S=long_schedule(W,H,a,b)
    assert S.count==N
    ran=Random(55)
    for i in sorted({0,S.moves-1,S.moves,*[ran.randrange(S.moves+1) for _ in range(4)]}):
        for j in sorted({0,S.parts(i)//2,max(0,S.parts(i)-1)}):
            if j>=S.parts(i):
                continue
            for r in sorted({0,max(0,S.runs(i,j)-1)}):
                if r>=S.runs(i,j):
                    continue
                g=S.grid_at(i,j,r)
                if g:
                    check_grids(W,H,a,b,g.rows*g.columns,
                                [(g.x,g.y,g.w,g.h,g.columns,g.rows)])
                    stats['indexed_boxes']+=1


def small_models(stats,standalone):
    rng=Random(13)
    seen=set()
    for _ in range(500):
        k=rng.randint(1,4)
        z=rng.randint(6,95)
        tau=rng.randint(1,3)
        L=k*tau+rng.randint(1,5)
        if gcd(k,z)>1 or gcd(L,tau)>1 or z<2*k:
            continue
        beta=rng.randint(k,max(k,z//3))
        q=rng.randint(1,max(1,z//(2*k)))
        w=rng.randint(2,6)
        s=rng.randint(1,tau)
        a=z*L+k*tau
        rem=(-pow(z,-1,k))%k
        b=4*a**3+(rem*a+L)//k
        D=a+w*L+s
        F=q*L-tau
        H=(beta+z+q*k)*b-F
        width=800*a**4+1+rng.randrange(a)
        W=width*b-D
        p=bounds(W,H,a,b)
        if p is None:
            continue
        assert (p.k,p.z,p.tau,p.L,p.w,p.s,p.beta,p.q)==(k,z,tau,L,w,s,beta,q)
        algebra(p,stats)
        seen.add(k)
        if not standalone:
            from gap_return import gap_plan
            prior=gap_plan(W,H,a,b)
            assert prior.lower==p.upper and prior.move.cost==p.E+1
            stats['prior_agreements']+=1
    assert seen=={1,2,3,4}


def local(stats):
    # Independent peak transitions at the requested K and at both edge values.
    for K in (3,1444,2**128):
        R=9*K+1
        for dx,change in product((0,1),range(-5,6)):
            for prior1,a1,prior2,a2 in product(range(6),repeat=4):
                if prior1>a1 or prior2>a2:
                    continue
                prev=(4+a1-prior1)*K
                nxt=(4+a2-prior2)*K
                diff=4*K*dx+R*(dx-change)+K*(a2-a1)
                if max(0,nxt-prev)<=diff<=nxt:
                    assert change==dx
                    assert 4*change+a2-a1>=0 and 4*change+prior2-prior1>=0
                    stats['admitted_transitions']+=1
                stats['transition_pairs']+=1
    # The coordinate map may have a nontrivial divisor.
    for k,a,v in ((1,19,11),(2,24,7),(3,111,21),(4,179,25),(4,260,27)):
        valid=set(range(k*v,a))
        positions=[j for j in range(a+v) if (k*j)%a in valid]
        assert all(v<=p<a for p in positions)
        assert len(positions)==a-k*v
        for start in range(k*v):
            vals=list(range(start,a,k))
            assert len(valid.intersection(vals))>=len(valid)//k
            stats['central_progressions']+=1


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("This audit requires assertions.")
    standalone='--standalone' in argv
    stats=Counter()
    sample_arithmetic(stats)
    short_boards(stats)
    local(stats)
    print('Initial tests passed',dict(stats),flush=True)
    small_models(stats,standalone)
    variable(stats,standalone)
    print('All checks passed',dict(stats))
