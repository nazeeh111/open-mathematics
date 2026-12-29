"""Direct stage-by-stage and geometric checks for the grouped rule."""
from collections import Counter
from math import gcd
from random import Random

from audit_turns import check
from cyclic import verify_grids
from grouped_sweeps import GroupedReader, plans
from interlaced_columns import _data, _upper
from test_interlaced_columns import boxes


def ceil(x,y):
    return -(-x//y)


def direct(s):
    t=s.t
    size=min(t.h,t.n) if s.plan.order else 1
    drop,extra=divmod(t.n,size)
    drops=[drop+1]*extra+[drop]*(size-extra)
    if s.plan.order<0:
        drops.reverse()
    n=t.n
    values=[(t.q,t.n),(ceil(t.n*t.tau,t.L),t.n)]
    old=kept=0
    ranks=[(True,0)]*(t.q-values[1][0])
    for d in drops:
        i=ceil(n*t.tau,t.L)
        n-=d
        j=ceil(n*t.tau,t.L)
        cost=max(0,ceil(i*t.L-n*t.tau-t.F,t.b))
        old+=cost
        if j<i:
            kept+=cost
            stage=len(values)-1
            ranks.extend([(False,stage)]*(values[-1][1]-n))
            ranks.extend([(True,stage)]*(i-j))
            values.append((j,n))
    assert n==0 and values[-1]==(0,0)
    assert len(ranks)==s.T
    assert len(values)==s.s+2 and kept==s.stages.loss<=old
    assert values==[s.stages.left(i) for i in range(s.s+2)]
    A=B=0
    for j,(positive,i) in enumerate(ranks):
        assert s._group(j)==(i,positive,A,B)
        A+=positive
        B+=not positive
    exposure=sum((t.W+t.delta*((t.q if j<t.k else 0)
                 +(t.n if j<t.z else 0)))%t.a for j in range(t.beta))
    assert s.count*t.a*t.b==t.W*t.H-t.D*t.F-t.b*exposure-kept*t.a*t.b
    return old-kept


def test(args,stats,geometry=True):
    W,H,a,b=args
    entries=plans(*args)
    assert len(entries)==3
    t=_data(W,H,a,b,False)
    J=-t.delta*pow(b,-1,a)%a
    assert not plans((1+t.q+t.n)*J*b+t.D,H,a,b)
    for entry in entries:
        s=GroupedReader(*args,entry)
        assert s.count<=_upper(t)
        saved=direct(s)
        stats["plans"]+=1
        if not geometry:
            continue
        layout=list(boxes(s))
        check(*args,entry.count,layout)
        stats["layouts"]+=1
        stats["grids"]+=len(layout)
        stats["k>z" if t.k>t.z else "k<z" if t.k<t.z else "k=z"]+=1
        stats["empty_first"]+=int(s.stages.left(1)[0]==t.q)
        stats["unused_bands"]+=int(t.beta>s.K)
        stats["merged"]+=int(entry.order!=0 and s.s<min(t.n,t.h))
        stats["strict_gain"]+=int(saved>0)
        stats["below_old_width"]+=int(t.Q*b<b+2*s.T*(a*b+a))
        assert len(layout)<=5*s.T+2*s.s+4
    stats["boards"]+=1


def run():
    rng=Random(547199)
    stats=Counter()
    for a in range(3,11):
        for b in range(a+1,5*a):
            if gcd(a,b)>1:
                continue
            for beta in range(1,a-1):
                for m in range(beta+1,a):
                    F=-m*b%a
                    H=(beta+m)*b+F
                    for D in range(a+1,b-F):
                        if D%a==0:
                            continue
                        t=_data(b+D,H,a,b,False)
                        if not t:
                            continue
                        J=-D*pow(b,-1,a)%a
                        Q=(1+t.q+t.n)*J+1
                        test((Q*b+D,H,a,b),stats,rng.randrange(7)==0)
    print("Boundary",dict(stats),flush=True)
    stats=Counter()
    while stats["boards"]<800:
        a=rng.randrange(4,64)
        b=a*rng.randrange(2,100)+rng.randrange(1,a)
        if gcd(a,b)>1:
            continue
        m=rng.randrange(2,a)
        beta=rng.randrange(1,m)
        F=-m*b%a
        if rng.randrange(2):
            F+=a*rng.randrange(min(m,1+(b-a-F-1)//a))
        if F>=b-a-1:
            continue
        D=rng.randrange(a+1,b-F)
        H=(beta+m)*b+F
        t=_data(b+D,H,a,b,False)
        if not t:
            continue
        J=-D*pow(b,-1,a)%a
        Q=(1+t.q+t.n)*J+1+rng.randrange(a)
        test((Q*b+D,H,a,b),stats)
    print("Random",dict(stats),flush=True)


def giant():
    # The slope ratio is 1:2 up to a small perturbation. About half of
    # the unit drops disappear even when the schedule has enormous length.
    r=2**160
    tau=r+1
    L=2*tau+1
    a=L+tau
    b=(r+3)*a+tau
    q,n=r//2+1,r
    F=q*L-n*tau
    m=q+n
    H=(m+1)*b+F
    D=n*a+1
    J=-D*pow(b,-1,a)%a
    W=((1+m)*J+1)*b+D
    args=W,H,a,b
    p=plans(*args)[1]
    s=GroupedReader(*args,p)
    assert s.s<n and s.s.bit_length()>=159
    slots=sorted({0,1,s.s,2*s.s,2*s.s+2,s.slots//2,s.slots-1,s.slots-2,s.slots-3})
    selected=[g for j in slots if (g:=s.grid_at(0,j))]
    assert verify_grids(*args,1,selected)
    print("Large joined stages",n,"to",s.s,"at",len(selected),"nonempty queries")


if __name__=="__main__":
    run()
    giant()
