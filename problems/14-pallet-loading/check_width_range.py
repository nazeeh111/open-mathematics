"""Independent parameter generation and checks for the last two sections.

This script exercises the unreduced width by counting all extra tiles
in an appended strip and comparing with both bar products. It tests
true and false sides of the exact integer comparisons.
"""
from collections import Counter
from math import gcd
from random import Random

from audit_turns import check
from cyclic import verify_grids
from interlaced_columns import _data, _upper
from linear_sweeps import certificates, Reader
from sweep_thresholds import ThresholdReader, threshold, decide, verify
from test_interlaced_columns import boxes


def bar(W,H,a,b):
    D,F=W%b,H%b
    return (W*H-min(D*F,(b-D)*(b-F)))//(a*b)


def audit_shape(r,beta,c,tau,b,delta,Q,stats,*,full=False,giant=False,first=False):
    a=(beta+1)*tau+c
    m=(r+1)*beta+r
    F=tau+(r+1)*c
    H=(m+beta)*b+F
    T=2*r+1
    J=-delta*pow(b,-1,a)%a
    W0=Q*b+delta
    x=(W0+(r+1)*delta)%a
    y=(W0+T*delta)%a
    e=(beta-1)*x+y
    assert 0<=e<min(c,delta,a-delta)
    assert Q>=(T+(beta!=1))*J+1 and r*a+delta+F<b
    quot,rem=divmod(a-e-1,F)
    endpoint=((quot+1)*b-F+rem-delta)//a
    assert r<=endpoint<b
    if first:
        assert c%r==2
        assert endpoint==((r-1)*((c-2)//r)+2)*(r+1)
    # Verify the last index by the actual bar-bound change, with no cap formula.
    baseN,remain=divmod((W0+r*a)*H-(delta+r*a)*F-b*e,a*b)
    assert not remain
    for h in (endpoint,endpoint+1):
        comparison=bar(W0+h*a,H,a,b)-baseN-(h-r)*(m+beta)
        assert comparison>=0 and (comparison==0)==(h==endpoint)
    basic=m*delta+beta*(W0%a)==a+e
    direct=beta>=r-1 and Q>=T*J+r
    staged=Q>=(T+int(beta>1))*J+1
    stats["shapes"]+=1
    stats["unequal_band_residues"]+=int(x!=y)
    stats["nonzero_excess"]+=int(e>0)
    indices=sorted({0,1,r-1,r,r+1,(b-delta+a-1)//a,endpoint//2,endpoint})
    for h in indices:
        if h>endpoint:
            continue
        W=W0+h*a
        args=W,H,a,b
        N=baseN+(h-r)*(m+beta)-int(h<r)
        p=threshold(*args)
        if h<r and not (basic or direct or (h>=1 and staged)):
            assert p is None or p.swapped
            stats["outside"]+=1
            continue
        assert p is not None and p.count==N and (p.h,p.r,p.beta,p.excess)==(h,r,beta,e)
        assert verify(*args,N,p) and not verify(*args,N+1,p)
        assert decide(*args,N) and not decide(*args,N+1)
        assert bar(*args)==N+int(h<r)
        if h<r:
            raw=_data(W,H,a,b,False)
            assert raw is not None and _upper(raw)==N
        stats[p.method]+=1
        stats["staged_below_previous_width"]+=int(
            p.method in ("single_stage","grouped") and Q*b<b+2*T*(a*b+a))
        stats["tested"]+=1
        stats["past_first_period"]+=int(delta+h*a>=b)
        stats["other_bar_product"]+=int(W%b+F>b)
        stats["area_permits_more"]+=int(W*H//(a*b)>N)
        if full:
            s=ThresholdReader(*args)
            grids=list(boxes(s))
            check(*args,N,grids)
            stats["full_layouts"]+=1
            stats["boxes"]+=len(grids)
            if h>r:
                g=grids[-1]
                assert g.x==W0+r*a and g.columns==h-r and g.rows==m+beta
        if giant:
            s=ThresholdReader(*args)
            spots=[]
            for i in sorted({0,s.frames//2,s.frames-1}):
                for j in sorted({0,s.parts(i)//2,s.parts(i)-1}):
                    for k in sorted({0,s.runs(i,j)-1}):
                        g=s.grid_at(i,j,k)
                        if g:
                            spots.append(g)
            assert verify_grids(*args,1,spots)
            stats["giant_layouts"]+=1
            stats["spots"]+=len(spots)


def generate():
    rng=Random(271228)
    stats=Counter()
    for r in range(3,27):
        for ell in (1,2,9):
            c=r*ell+2
            tau=(r*r-1)*c+1
            a=c*(tau+1)
            b=(r+1)*a+tau
            delta=a//r
            Q0=(2*r+2)*delta+1
            Q=Q0+((1-(r+2)*delta)*pow(b,-1,a)-Q0)%a
            audit_shape(r,c-1,c,tau,b,delta,Q,stats,full=r<=6,first=True)
    for r in range(2,27):
        for e in (0,1,9,2**14):
            c=e+1
            tau=(r*r-1)*c+1
            a=2*tau+c
            b=(r+1)*a+tau
            Q=4*(r+1)+(e*pow(b,-1,a))%a
            audit_shape(r,1,c,tau,b,c,Q,stats,full=r<=6)
    print("Named families",dict(stats),flush=True)
    stats=Counter()
    for _ in range(5000):
        r=rng.randrange(2,21)
        beta=rng.randrange(1,2*r+1)
        c=rng.randrange(1,6*r+1)
        tau=(r*r-1)*c+rng.randrange(1,6*c+1)
        if gcd(tau,c)!=1:
            continue
        a=(beta+1)*tau+c
        b=(r+2+rng.randrange(4))*a+tau
        x=rng.randrange(0,max(1,1+(c-1)//max(1,beta-1)))
        y=rng.randrange(0,c-(beta-1)*x)
        options=[(s*a+y-x)//r for s in range(1,r) if (s*a+y-x)%r==0]
        if not options:
            continue
        delta=rng.choice(options)
        if min(delta,a-delta)<=(beta-1)*x+y:
            continue
        J=-delta*pow(b,-1,a)%a
        T=2*r+1
        Q0=rng.choice(((T+(beta>1))*J+1,(T+1)*J+r,1+2*T*a+(2*T*a+b-1)//b))
        Q=Q0+((x-(r+2)*delta)*pow(b,-1,a)-Q0)%a
        audit_shape(r,beta,c,tau,b,delta,Q,stats,full=stats["shapes"]<180)
        if stats["shapes"]==600:
            break
    print("Free residues",dict(stats),flush=True)
    stats=Counter()
    for r in ((1<<100)+13,1<<300):
        for ell in (1,(1<<129)+1):
            c=r*ell+2
            tau=(r*r-1)*c+1
            a=c*(tau+1)
            b=(r+1)*a+tau
            delta=a//r
            Q0=(2*r+2)*delta+1
            Q=Q0+((1-(r+2)*delta)*pow(b,-1,a)-Q0)%a
            audit_shape(r,c-1,c,tau,b,delta,Q,stats,giant=True,first=True)
    print("Large direct queries",dict(stats),flush=True)


def closed():
    # Deliberately make all terminal phases waste a-1, with d=a*beta.
    r=2**140+1
    c=r+2
    beta=c-1
    tau=(r*r-1)*c+1
    a=c*(tau+1)
    b=a*a*beta+tau
    T=2*r+1
    delta=a//r
    D=r*a+delta
    F=tau+(r+1)*c
    H=((r+1)*c-1+beta)*b+F
    start=b+2*T*(a*b+a)
    Z=(start+a*b-1)//(a*b)
    Q0=(Z+4+(2*a*beta+1)*(32*beta+40))*a
    Q=Q0+((-1-(r+2)*delta)*pow(b,-1,a)-Q0)%a
    W=Q*b+D
    args=W,H,a,b
    plans={p.method:p for p in certificates(*args)}
    assert plans["closed"].count==(W*H-D*F)//(a*b)
    assert plans["closed"].count-plans["passes"].count==beta-1
    reader=Reader(*args,plans["closed"])
    spots=[]
    for i in sorted({0,1,2,3,reader.frames//2,reader.frames-2,reader.frames-1}):
        for j in sorted({0,1,2,3,reader.parts(i)//2,reader.parts(i)-1}):
            for k in sorted({0,reader.runs(i,j)//2,reader.runs(i,j)-1}):
                g=reader.grid_at(i,j,k)
                if g:
                    spots.append(g)
    assert verify_grids(*args,1,spots)
    print("Large closed correction",reader.frames.bit_length(),"frame bits,",len(spots),
          "nonempty grids. Gain",beta-1,flush=True)


if __name__=="__main__":
    generate()
    closed()
