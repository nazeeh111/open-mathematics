"""Reproduce geometric and arithmetic checks for the unbounded-excess note."""
from collections import Counter
from dataclasses import replace
from math import gcd
from random import Random

from audit_turns import check
from cyclic import verify_grids
from interlaced_columns import _upper, _data, bounds, _missing
from linear_sweeps import Reader, certificates, verify
from test_interlaced_columns import boxes


def instances(one_limit=12):
    for a in range(3,one_limit+1):
        for b in range(a+1,4*a+1):
            if gcd(a,b)>1:
                continue
            for beta in range(1,a-1):
                for m in range(beta+1,a):
                    F=-m*b%a
                    H=(beta+m)*b+F
                    for D in range(1,b-F):
                        if D%a==0:
                            continue
                        t=_data(a*b+D,H,a,b,False)
                        if not t:
                            continue
                        T=t.q+t.n
                        threshold=1+2*T*a+(2*T*a+b-1)//b
                        J=(-D*pow(b,-1,a))%a
                        yield t,threshold,T*J+t.n


def counts(t,method,order):
    """Direct check of the sums over each band and stage."""
    a,b=t.a,t.b
    debt=0
    loss=0
    split=method=="split"
    for j in range(t.beta):
        debt+=(t.W+int(j<t.k)*t.q*(t.D if split else t.delta)
               +int(j<t.z)*t.n*(t.D-b if split else t.delta-a))%a
    if split:
        debt+=t.n*t.tau
    else:
        if method=="closed":
            debt=t.excess
        s=min(t.h,t.n)
        small,extra=divmod(t.n,s)
        drops=[small+1]*extra+[small]*(s-extra)
        if order<0:
            drops.reverse()
        n=t.n
        for step in drops:
            q=(n*t.tau+t.L-1)//t.L
            n-=step
            loss+=max(0,(q*t.L-n*t.tau-t.F+b-1)//b)
        assert loss==min(_missing(t,-1),_missing(t,1))
    exact,rem=divmod(t.W*t.H-t.D*t.F-b*debt,a*b)
    assert rem==0
    return exact-loss


def verify_case(args,stats,layout=True):
    W,H,a,b=args
    for plan in certificates(*args):
        assert verify(*args,plan.count,plan)
        assert not verify(*args,plan.count+1,plan)
        assert not verify(*args,1,replace(plan,order=bool(plan.order)))
        assert not verify(*args,1,replace(plan,count=plan.count+1))
        s=Reader(*args,plan)
        t=s.t
        assert plan.count==counts(t,plan.method,plan.order)
        assert plan.count<=_upper(t)
        stats[plan.method+"_counts"]+=1
        if layout:
            grids=list(boxes(s))
            check(*args,plan.count,grids)
            stats[plan.method+"_layouts"]+=1
            stats[plan.method+"_grids"]+=len(grids)
            stats["k<z" if t.k<t.z else "k>z" if t.k>t.z else "k=z"]+=1
            stats["inactive_packet"]+=int(max(t.k,t.z)<t.beta)
            if plan.method=="passes":
                stats["strictly_shorter"]+=int(t.beta>=2 and W<
                    ((4*s.T+4)*s.T+2)*a*b)
            if plan.method=="split":
                assert len(grids)<=3*s.T+3
            if plan.method=="passes":
                assert len(grids)<=5*s.T+2*s.s+4
            if plan.method=="paired":
                assert len(grids)<=4*s.T+3*s.s+5


def general():
    rng=Random(282612)
    stats=Counter()
    # Exact boundaries, plus inputs immediately below each sufficient bound.
    for t,large,small in instances(9):
        J=-t.D*pow(t.b,-1,t.a)%t.a
        reduced=(t.q+t.n+1)*J+1
        paired=(t.k>=t.z and t.q==t.n+1 and t.h>=t.n and t.L>=t.tau
                and t.n*t.tau>(t.n-1)*t.L)
        tests={large-1,large,small-1,small}
        if paired:
            tests.update({reduced-1,reduced})
        for Q in sorted(tests):
            args=Q*t.b+t.D,t.H,t.a,t.b
            names={p.method for p in certificates(*args)}
            assert ("split" in names)==(Q>=small)
            assert ("passes" in names)==(Q>=large and t.h>0)
            assert ("paired" in names)==(Q>=reduced and paired)
            stats["boards"]+=1
            verify_case(args,stats,rng.randrange(45)==0 or paired)
    # Exercise both signs and inactive bands at larger random sizes.
    for _ in range(3600):
        a=rng.randrange(4,75)
        b=rng.randrange(2*a,64*a)
        if gcd(a,b)>1:
            continue
        m=rng.randrange(2,a)
        beta=rng.randrange(1,m)
        F=-m*b%a
        F+=a*rng.randrange(min(m,1+(b-F-1)//a))
        if b<=F+1:
            continue
        D=rng.randrange(1,b-F)
        H=(m+beta)*b+F
        t=_data(a*b+D,H,a,b,False)
        if not t:
            continue
        T=t.n+t.q
        Q=1+2*T*a+(2*T*a+b-1)//b+rng.randrange(a)
        args=Q*b+D,H,a,b
        stats["random"]+=1
        verify_case(args,stats)
    # Width chosen on the boundary of the closed correction.
    for a in range(5,10):
        for beta in range(2,min(a-1,5)):
            for ell in range(1,a):
                if gcd(a,ell)>1:
                    continue
                b=a*a*beta+ell
                for m in range(beta+1,a):
                    F=-m*b%a
                    H=(beta+m)*b+F
                    D=a+1
                    t=_data(a*b+D,H,a,b,False)
                    if not t:
                        continue
                    T=t.n+t.q
                    Z=(b+2*T*(a*b+a)+a*b-1)//(a*b)
                    target=(Z+(2*a*beta+1)*(32*beta+40)+4)*a
                    for Q in range(target-1,target+3):
                        args=Q*b+D,H,a,b
                        plans=certificates(*args)
                        if any(p.method=="closed" for p in plans):
                            assert Q>=target
                            stats["corrections"]+=1
                            verify_case(args,stats,stats["corrections"]<=25)
    print("General",dict(stats),flush=True)
    args=722,137,4,45
    p,=certificates(*args)
    layout=list(boxes(Reader(*args,p)))
    assert p.count==549 and len(layout)==7 and verify_grids(*args,549,layout)
    assert args[0]*args[1]//(args[2]*args[3])==549
    check(*args,p.count,layout)
    print("Test gap",args,p.count,layout,flush=True)


def family(r,h,ell=1,padding=0,periods=0,tight=False):
    if r<3 or min(h,padding,periods)<0 or ell<1:
        raise ValueError("invalid parameter")
    c=r*ell+2*int(tight)
    beta=c-1
    tau=(r*r-1)*c+1
    a=c*(tau+1)
    b=(r+1+padding)*a+tau
    m=(r+1)*c-1
    F=tau+(r+1)*c
    H=(beta+m)*b+F
    T=2*r+1
    delta=a//r
    Q0=(T+1)*delta+1 if tight else 1+2*T*a+(2*T*a+b-1)//b
    Q=Q0+((1-(r+2)*delta)*pow(b,-1,a)-Q0)%a+periods*a
    D=h*a+delta
    if D+F>=b:
        raise ValueError("offset outside range")
    W=Q*b+D
    N,rem=divmod(W*H-D*F-b*beta,a*b)
    assert not rem and (H-beta*b)%a==0
    return (W,H,a,b),N-int(h<r)


def sharp(r,h,ell,padding,periods,stats,expand=False,giant=False,tight=False):
    args,N=family(r,h,ell,padding,periods,tight)
    W,H,a,b=args
    upper,old=bounds(*args)
    assert upper==N
    plans=certificates(*args)
    expected="split" if h<r else ("paired" if tight else "passes")
    p,=[p for p in plans if p.method==expected]
    assert p.count==N and verify(*args,N,p)
    assert not verify(*args,N+1,p)
    s=Reader(*args,p)
    t=s.t
    assert t.n==r and t.q==r+1 and t.beta==t.excess==r*ell+2*int(tight)-1
    assert (t.k,t.z)==(t.beta,1)
    assert t.n*t.tau-(r-1)*t.F==1
    assert t.excess<min(t.delta,a-t.delta,b-t.D-t.F,t.beta+1,t.tau)
    stats["instances"]+=1
    stats[expected]+=1
    stats["improved_plans"]+=int(N>old.count)
    if expand:
        layout=list(boxes(s))
        check(*args,N,layout)
        stats["expanded"]+=1
        stats["grids"]+=len(layout)
        assert N==counts(t,p.method,p.order)
        assert min((-i*b%a,i) for i in range(1,t.m+1))==(t.beta+1,t.beta+1)
    if giant:
        indices=sorted({0,1,s.parts(0)//2,s.parts(0)-1,s.parts(0)-2,s.parts(0)-3,
                        s.parts(0)//3,s.parts(0)*2//3})
        sample=[g for i in indices if (g:=s.grid_at(0,i))]
        assert verify_grids(*args,1,sample)
        stats["giant"]+=1
        stats["spots"]+=len(sample)
    return args,N,old.count,s.parts(0)


def thresholds():
    stats=Counter()
    for tight in (False,True):
        for r in range(3,18):
            for ell in (1,2,7):
                for h in range(r+3):
                    sharp(r,h,ell,2,r%3,stats,expand=r<=8,tight=tight)
        for r in (2**90,2**300):
            for ell in (1,2**170):
                for h in (0,1,r//2,r-1,r):
                    sharp(r,h,ell,0,0,stats,giant=True,tight=tight)
        for h in range(4):
            print("Family 3",tight,h,
                  sharp(3,h,1,0,0,stats,expand=True,tight=tight),flush=True)
    print("Thresholds",dict(stats),flush=True)


if __name__=="__main__":
    thresholds()
    general()
