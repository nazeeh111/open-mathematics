"""Independent box and rank replay for round_loss. Run assertions enabled."""
from collections import Counter
from math import gcd
from random import Random
from round_loss import Board, Plan, build, capacity, periods, ceil_ratio, rotation_rate, minimum


def check(P,d,expected,stats,expand=False,spare=0):
    S=build(P,d,spare)
    assert S is not None and S.valid() and S.loss==expected,(P,d,S,expected)
    assert S.width()==P.q*P.t*P.b+d*(P.p*P.a-P.q*P.b)+spare
    boxes=[]
    index=0
    for i in range(P.t):
        assert index==S.prefix(i)
        for G in S.grids(i):
            assert (G.w,G.h) in ((P.a,P.b),(P.b,P.a))
            assert min(G.cols,G.rows)>0 and min(G.x,G.y)>=0
            X=G.x+G.cols*G.w
            Y=G.y+G.rows*G.h
            assert X<=S.width() and Y<=P.H,(P,S,i,G,X,Y)
            boxes.append((G.x,G.y,X,Y))
            for k in (range(G.count) if expand else [0,G.count-1]):
                j,r=divmod(k,G.cols)
                assert S.tile(index+k)==(G.x+r*G.w,G.y+j*G.h,G.w,G.h)
                stats["rank reads"]+=1
            index+=G.count
    assert index==P.t*(P.q*P.f+P.p*P.s)-S.loss
    # Literal sweep in the input units. Compare every active pair.
    active=[]
    for x,y,r,h in sorted(boxes):
        active=[g for g in active if g[0]>x]
        for x1,y1,h1 in active:
            assert h<=y1 or h1<=y,(P,S,x,y,r,h,x1,y1,h1)
        active.append((r,y,h))
    stats["grids"]+=len(boxes)
    stats["boards"]+=1
    stats["loss "+str(expected)]+=1


def cases():
    stats=Counter()
    rng=Random(1703)
    for s in range(1,7):
        for f in range(s+1,4*(s+1)+s):
            c,L=periods(s,f)
            _,M,n=rotation_rate(s,f)
            for d in set([1,n,n+1]):
                if not d:
                    continue
                for step in (1,):
                    q=f*step+1
                    p=q+step
                    u=rng.randrange(1,9)*step
                    # primitive and delta=step
                    a=q*(u//step)+1
                    b=a+u
                    v=step
                    R=u//step
                    h=capacity(s,f,d)
                    B=capacity(s,f-s-1,R)
                    n=capacity(s,f-s-1,2*R)
                    for t,k in [(h,0),(h+B,1),(h+B+1,2),(h+n,2)]:
                        P=Board(a,b,p,q,f,s,t)
                        check(P,d,k,stats)
                        if L and s%(f%(s+1)-1):
                            stats['nondivisible']+=1
                        if L and c==2:
                            stats["rotation c'=1"]+=1
    print("Family",stats,flush=True)


def arbitrary():
    stats=Counter()
    rng=Random(21057)
    for _ in range(450):
        s=rng.randrange(1,13)
        f=rng.randrange(s+1,6*(s+1))
        c,L=periods(s,f)
        step=rng.randrange(1,7)
        q=f*step+rng.randrange(0,9)
        p=q+step
        if gcd(p,q)>1:
            continue
        u=rng.randrange(1,38)
        a0=q*u//step+1
        a=rng.randrange(a0,a0+max(1,u//step))
        b=a+u
        v=p*a-q*b
        d=rng.randrange(1,6)
        t=rng.randrange(1,38)
        P=Board(a,b,p,q,f,s,t)
        assert P.valid()
        h=capacity(s,f,d)
        k=0
        spare=rng.randrange(v)
        while h+capacity(s,f-s-1,(k*u+spare)//v)<t and k<=q:
            k+=1
        if k<=q:
            check(P,d,k,stats,spare=spare)
        else:
            assert build(P,d,spare) is None
            stats["outside"]+=1
    print("Arbitrary",stats,flush=True)


def thresholds():
    stats=Counter()
    rng=Random(819)
    for _ in range(3400):
        s=rng.randrange(1,100)
        e=rng.randrange(s+1)
        f=rng.randrange(1,20)*(s+1)+e
        step=rng.randrange(1,5)
        q=f*step+1
        p=q+step
        t=rng.randrange(2,500)
        c,L=periods(s,f)
        D=ceil_ratio(s*t,c*s+max(0,e-1))
        E=ceil_ratio((s+1)*t,s+f+1)
        if D==1:
            continue
        u=step*(D-1)
        a=q*(D-1)+1
        b=a+u
        P=Board(a,b,p,q,f,s,t)
        assert P.valid()
        # Check unconditionally for floor(u/delta)>=D-1.
        assert P.delta==step
        assert build(P,D-1).loss<=2
        if E<D:
            assert build(P,D-1).loss==1
            assert build(P,E).loss==1
            stats["gap"]+=1
        assert build(P,1).loss<=2
        G=minimum(s,f,t)
        assert P.thresholds()==(E,D,G)
        assert capacity(s,f,G-1)<t<=capacity(s,f,G)
        if L and G<ceil_ratio(t*L,c*L+1):
            stats['improved bound']+=1
        assert D<=G and build(P,G).loss==0
        if L and s%(e-1):
            stats["nondivisible"]+=1
            stats["unresolved threshold"]+=D<G
        else:
            assert D==G
        if D>=4:
            assert build(P,D-1).loss==1
        if step==1:
            assert D*P.delta<=P.next_price
        # Exact threshold hypothesis for arbitrary step in a second parameterization.
        a=q*(2*step*D)+1
        P=Board(a,a+2*step*step*D,p,q,f,s,t)
        assert D*P.delta<=P.next_price
        assert build(P,1).loss==1
        if step>1:
            stats['primitive gap']+=1
        stats["inputs"]+=1
    print("Thresholds",stats,flush=True)


def large():
    stats=Counter()
    rng=Random(1911)
    for bits in (64,256,1024,2048):
        s=(1<<bits)+4
        for c in (2,1<<(bits//3)):
            for e in [0,1,2,1+s//2,1+(s+1)//3]:
                f=(c-1)*(s+1)+e
                q=f
                p=q+1
                d=(1<<bits)+3
                u=3*d+7
                a=q*u+1
                b=a+u
                h=capacity(s,f,d)
                for k in (0,1,2):
                    t=h+capacity(s,f-s-1,k*u)
                    P=Board(a,b,p,q,f,s,t)
                    S=build(P,d)
                    assert S.valid() and S.loss==k and S.prefix(t)==P.N-k
                    for z in [0,S.prefix(1),S.prefix(h)-1,P.N-k-1]+[
                            rng.randrange(P.N-k) for _ in range(6)]:
                        x,y,w,z=S.tile(z)
                        assert 0<=x<=S.width()-w and 0<=y<=P.H-z
                        stats["rank reads"]+=1
                    stats["max t bits"]=max(stats["max t bits"],t.bit_length())
                    stats["max N bits"]=max(stats["max N bits"],P.N.bit_length())
                    stats["boards"]+=1
    print("Large",stats,flush=True)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("tests need assertions")
    tiny=Counter()
    for s,f,q,u,t,d in [(2,4,4,1,3,1),(2,4,4,1,4,1),(2,5,5,2,5,1),
                        (3,6,6,3,8,1),(3,6,6,3,9,1)]:
        P=Board(q*u+1,(q+1)*u+1,q+1,q,f,s,t)
        check(P,d,build(P,d).loss,tiny,True)
    print("Tiny",tiny,flush=True)
    thresholds()
    large()
    arbitrary()
    cases()
