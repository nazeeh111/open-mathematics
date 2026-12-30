"""Independent small optimizers, compact certificate checks and binary stress tests.

Run python3 -B -u audit_interleaved_layers.py with assertions enabled.
No external package is required. The bounded searches are test oracles only.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from random import Random

import interleaved_layers as il


def projected(W, H, a, b):
    """All integral start times and multiplicities. One bit per split."""
    stride = 1+(W//a)*(H//b)

    @lru_cache(None)
    def extend(room, recent_h, recent_v):
        if room < a:
            return 1
        avail = W-b*sum(recent_h)-a*sum(recent_v)
        result = 0
        for k in range(avail//b+1):
            v = (avail-k*b)//a if room >= b else 0
            for l in range(v+1):
                tail = extend(room-1, (recent_h+(k,))[1:], (recent_v+(l,))[1:])
                result |= tail << (stride*k+l)
        return result

    mask = extend(H, (0,)*(a-1), (0,)*(b-1))
    extend.cache_clear()
    return [(mask >> l) & sum(1 << (stride*k) for k in range(1+(W//b)*(H//a)))
            for l in range(stride)], stride


def expand(plan, b):
    placed = []
    for n,x,y,w,h,c,s,u,v in plan:
        for i in range(n):
            assert c+i*v >= 1 and s >= 1
            for row in range(s):
                for col in range(c+i*v):
                    placed.append((x+i*u+col*w, y+i*b+row*h, w, h))
    return placed


def check_tiles(z, plan, read_all=False):
    W,H,a,b,k,l = z
    assert il.verify(*z,plan)
    tiles = expand(plan,b)
    assert sum(w==b for x,y,w,h in tiles)==k and len(tiles)==k+l
    cells = set()
    for index,(x,y,w,h) in enumerate(tiles):
        assert (w,h) in ((a,b),(b,a)) and 0<=x<=W-w and 0<=y<=H-h
        if read_all:
            assert il.tile_at(*z,plan,index)==(x,y,w,h)
        for t in product(range(x,x+w),range(y,y+h)):
            assert t not in cells
            cells.add(t)


def brute_kind(W,H,a,b):
    P,R=W//b,W//a
    if any(i*R+P*((W-i*b)//a)>P*R for i in range(P+1)):
        return None
    U=H//b
    F=[(H-i*b)//a for i in range(1+U)]
    decreases=[x-y for x,y in zip(F,F[1:])]
    if decreases==sorted(decreases):
        return "concave"
    if decreases==[1+b//a]+[b//a]*(U-1):
        return "one"
    g=gcd(P,R)
    if P//g==2:
        for Q in (2*F[0],2*F[0]+1):
            if Q//(R//g)==U and [(Q-i*(R//g))//2 for i in range(1+U)]==F:
                return "parity"
    return None


def boards():
    stats=Counter()
    for a in range(1,5):
        for b in range(a+1,7):
            for W in range(b,15):
                for H in range(b,12):
                    args=W,H,a,b
                    kind=brute_kind(*args)
                    try:
                        got=il._data(*args)[6]
                    except NotImplementedError:
                        got=None
                    assert kind==got,args
                    if kind is None:
                        continue
                    rows,stride=projected(*args)
                    bounds=[(row.bit_length()-1)//stride for row in rows]+[-1]
                    stats["boards"]+=1
                    stats[kind]+=1
                    for l,best in enumerate(bounds):
                        assert il.maximum(*args,l)==best,(args,l,best)
                        for k in range(2+(W//b)*(H//a)):
                            z=(*args,k,l)
                            plan=il.solve(*z)
                            assert (plan is not None)==(k<=best),z
                            stats["requests"]+=1
                            if plan is not None:
                                check_tiles(z,plan)
                                stats["witnesses"]+=1
    print("Integral schedules",stats,flush=True)


def convolution(P,R,n,M):
    """All sums with n available parts, by literal max-plus convolution."""
    possible=[0]
    for _ in range(n):
        new=[-1]*(len(possible)+M)
        for i,x in enumerate(possible):
            for c in range(M+1):
                new[i+c]=max(new[i+c],x+(c*R)//P)
        possible=new
    ans=[]
    for cost,x in enumerate(possible):
        ans.extend([cost]*(x+1-len(ans)))
    return ans


def test_costs():
    checks=Counter()
    for P in range(1,15):
        for R in range(P,2*P+6):
            for M in range(1,P+1):
                d,x=il._record(P,R,M)
                assert 1<=d<=M and x==R*d//P and gcd(d,x)==1
                assert all(x*i>=d*(R*i//P) for i in range(1,M+1))
                for n in (1,2,3,4,7):
                    V=convolution(P,R,n,M)
                    for l,expected in enumerate(V):
                        cost,parts=il._levels(P,R,n,l,M)
                        assert cost==expected,(P,R,M,n,l,parts)
                        arr=[v for v,c in parts for _ in range(c)]
                        assert len(arr)==n and sum(arr)==l and arr==sorted(arr,reverse=True)
                        assert max(arr)*P<=M*R
                        nxt=il._levels(P,R,n+1,l,M)[1]
                        other=[v for v,c in nxt for _ in range(c)]
                        for i in range(1,n+1):
                            assert sum(other[:i])<=sum(arr[:i])<=sum(other[:i+1])
                        checks["cost and ordering"]+=1
    print("Direct convolutions",checks,flush=True)


def test_cap():
    rng=Random(98871)
    stats=Counter()
    for _ in range(450):
        P=rng.randrange(1,26)
        R=rng.randrange(P,3*P+2)
        m=R//P
        U=rng.randrange(2,12)
        j=rng.randrange(m+1)
        l=rng.randrange(R*U+1)
        values=[]
        for M in range(P+1):
            a=convolution(P,R,U,M)
            b=convolution(P,R,U+1,M)
            if len(a)>l:
                values.append((M+(m-j)*a[l]+j*b[l],M))
                stats["feasible caps"]+=1
        assert il._minimum(P,R,U,m,j,l)==min(values)
        stats["inputs"]+=1
        stats["larger cap better"]+=min(values)[1]>values[0][1]
    print("Complete cap searches",stats,flush=True)


def _raw_overlap(G,A,b):
    for i,j in product(range(G.times),range(A.times)):
        x,y=G.x+G.dx*i,G.y+b*i
        u,v=A.x+A.dx*j,A.y+b*j
        w,h=(G.columns+G.dcolumns*i)*G.width,G.rows*G.height
        s,t=(A.columns+A.dcolumns*j)*A.width,A.rows*A.height
        if x<u+s and u<x+w and y<v+t and v<y+h:
            return True
    return False


def overlap():
    stats=Counter()
    rng=Random(8113)
    for _ in range(15000):
        b=rng.randrange(2,50)
        a=rng.randrange(1,b)
        def run():
            n=rng.randrange(1,12)
            w,h=rng.choice(((a,b),(b,a)))
            s=rng.randrange(1,(b//h if n>1 else 12)+1)
            d=rng.randrange(-5,6)
            c=rng.randrange(1,9)+max(0,-d*(n-1))
            x,y=rng.randrange(500),rng.randrange(300)
            return il.Run(n,x,y,w,h,c,s,rng.randrange(-70,71),d)
        G,A=run(),run()
        hit=_raw_overlap(G,A,b)
        assert hit==il._overlap(G,A,b)==il._overlap(A,G,b),(G,A,b)
        stats[hit]+=1
    print("Literal overlap comparisons",stats,flush=True)


@lru_cache(None)
def slicing(X,Y,l):
    """Widths 4 and 3, heights 2 and 3, prescribing the second count."""
    if l>(X//3)*(Y//3):
        return float("-inf")
    if not l:
        return (X//4)*(Y//2)
    best=0
    for t in range(l+1):
        for z in range(1,X//2+1):
            best=max(best,slicing(z,Y,t)+slicing(X-z,Y,l-t))
        for z in range(1,Y//2+1):
            best=max(best,slicing(X,z,t)+slicing(X,Y-z,l-t))
    return best


def opening():
    z=66,32,8,11,10,12
    plan=il.solve(*z)
    check_tiles(z,plan,read_all=True)
    assert il.solve(*z[:4],11,12) is None
    wrong=0
    for i,G in enumerate(plan):
        for fake in (G._replace(x=-1),G._replace(y=32),G._replace(times=0),
                     G._replace(rows=True),G._replace(columns=0),G._replace(width=0)):
            assert not il.verify(*z,plan[:i]+(fake,)+plan[i+1:])
            wrong+=1
    assert not il.verify(*z,plan+plan)
    assert not il.verify(*z[:4],9,12,plan)
    # Check the reduced and original profile sets independently.
    for T,a,b,t,p,r in [(66,8,11,24,3,4),(32,8,11,8,2,3)]:
        assert [(T-b*i)//a for i in range(T//b+1)]==[(t-r*i)//p for i in range(t//r+1)]
    order=[24,36,40]
    results=[slicing(X,8,12) for X in order]
    assert results==[9,21,25]
    print("Opening",plan,"damaged runs",wrong+2,"slicing",list(zip(order,results)),flush=True)


def actual():
    stats=Counter()
    rng=Random(197699)
    for b in range(2,31):
        for a in range(1,b):
            for P in range(1,18):
                W=P*b+rng.randrange(b)
                H=rng.randrange(b,10*b+1)
                kind=brute_kind(W,H,a,b)
                try:
                    got=il._data(W,H,a,b)[6]
                except NotImplementedError:
                    got=None
                assert kind==got
                stats["profile tests"]+=1
                if got is None:
                    continue
                R=W//a
                l=rng.randrange(R*(H//b)+1)
                k=il.maximum(W,H,a,b,l)
                for x in (k,rng.randrange(k+1)):
                    z=W,H,a,b,x,l
                    plan=il.solve(*z)
                    assert len(plan)<=24
                    assert il.verify(*z,plan)
                    if W*H<5000:
                        check_tiles(z,plan)
                        stats["cell checks"]+=1
                    stats[got]+=1
                    stats["interior"]+=1<R%P<P-1
                assert il.solve(W,H,a,b,k+1,l) is None
    print("Original dimensions",stats,flush=True)


def giants():
    stats=Counter()
    # Height profile J-mi-1 for every positive i<=U.
    for bits in (21,129,511,1400):
        a=(1<<bits)+17
        m=(1<<(bits//3))+1
        b=m*a+1
        g=(1<<bits)+5
        P=g*a
        R=g*b
        W=P*b
        for j in (0,m//2,m):
            H=a*b+j*a
            assert il._data(W,H,a,b)[6]=="one"
            for l in (0,1,R+1,a*R//2+13,a*R-1):
                K=il.maximum(W,H,a,b,l)
                for k in (K,K//2):
                    z=W,H,a,b,k,l
                    plan=il.solve(*z)
                    assert il.verify(*z,plan) and len(plan)<=24
                    stats["witnesses"]+=1
                    stats["max runs"]=max(stats["max runs"],len(plan))
                    stats["max repetition bits"]=max(stats["max repetition bits"],
                                                    *(G.times.bit_length() for G in plan))
                    stats["max input bits"]=max(stats["max input bits"],
                                               *(u.bit_length() for u in z))
                    if k+l:
                        for i in {0,(k+l)//2,k+l-1}:
                            x,y,w,h=il.tile_at(*z,plan,i)
                            assert x+w<=W and y+h<=H and {w,h}=={a,b}
                            stats["tile reads"]+=1
                assert il.solve(W,H,a,b,K+1,l) is None
    g=(1<<1100)+19
    r=(1<<899)+1
    Q=(1<<2600)+3
    for l in [1,g*r,3*g*r+1,g*r*(Q//r)-1]:
        args=2*g*r,Q,2,r
        assert il._data(*args)[6]=="parity"
        k=il.maximum(*args,l)
        z=(*args,k,l)
        assert il.verify(*z,il.solve(*z))
        stats["parity"]+=1
    print("Binary stress",stats,flush=True)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    opening()
    overlap()
    actual()
    giants()
    test_costs()
    test_cap()
    boards()
