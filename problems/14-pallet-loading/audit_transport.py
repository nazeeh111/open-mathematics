"""Independent exact covers, path reversal and reader rank checks."""
from functools import lru_cache
from itertools import product
from collections import Counter
from random import Random
from math import gcd
import inverse_intervals as M
if not __debug__:raise RuntimeError('Enable assertions')
stat=Counter()
rng=Random(401)

def exact(B):
    W,H,a,b=B.W,B.H,B.a,B.b
    options=[]
    for y in range(H):
        for x in range(W):
            q=[]
            for w,h in ((a,b),(b,a)):
                if x+w<=W and y+h<=H:
                    bits=sum(((1<<w)-1)<<(W*j+x) for j in range(y,y+h))
                    q.append((bits,M.Grid(x,y,x+w,y+h,w,h)))
            if x%a==(0 if B.sigma>0 else a-1) and y%b==(0 if B.tau<0 else b-1):
                q.append((1<<(W*y+x),None))
            rng.shuffle(q)
            options.append(q)
    @lru_cache(None)
    def visit(mask,left):
        if not mask:return () if not left else None
        for shape,tile in options[(mask&-mask).bit_length()-1]:
            if shape&mask!=shape or tile is None and left==0:continue
            tail=visit(mask^shape,left-int(tile is None))
            if tail is not None:return ((tile,)+tail if tile else tail)
    out=visit((1<<(W*H))-1,B.t)
    stat['physical states']+=visit.cache_info().misses
    visit.cache_clear()
    return out

def paint(B,G):
    free=[(1<<B.W)-1 for y in range(B.H)]
    count=0
    for g in G:
        mask=((1<<(g.u-g.x))-1)<<g.x
        assert (g.w,g.h) in ((B.a,B.b),(B.b,B.a))
        assert 0<=g.x<g.u<=B.W and 0<=g.y<g.z<=B.H
        assert (g.u-g.x)%g.w==(g.z-g.y)%g.h==0
        count+=(g.u-g.x)*(g.z-g.y)//B.P
        for j in range(g.y,g.z):
            assert free[j]&mask==mask
            free[j]^=mask
    holes=set()
    for j,v in enumerate(free):
        while v:
            b=v&-v
            holes.add((b.bit_length()-1,j))
            v^=b
    assert count==B.n and len(holes)==B.t
    stat['grid lists painted']+=1
    stat['tiles painted in grids']+=count
    return holes

def brute_point(B,T,z,y=False):
    # No floor sums. Iterate backwards in the two independent orders.
    A,J=(B.t,1) if y else (1,B.t)
    while (-B.tau*z)%B.b>J:z-=B.a
    while (B.sigma*z)%B.a>A:z-=B.b
    i=B.sigma*(B.sigma*z%B.a)
    j=B.tau*(-B.tau*z%B.b)
    lift,rest=divmod(z-B.b*B.U*i-B.a*B.Z*j,B.P)
    assert not rest
    return T.b*T.U*i+T.a*T.Z*j+T.P*lift

def corresponding(B,T,tiles):
    old=paint(B,tiles)
    G=M.transport(B,T,tiles)
    assert len(G)<=len(tiles)
    wanted={(brute_point(B,T,x),brute_point(B,T,y,True)) for x,y in old}
    assert paint(T,G)==wanted
    back=M.transport(T,B,G)
    assert len(back)<=len(G) and paint(B,back)==old
    stat['exact transports']+=1

def scan():
    for a,b in product(range(3,12),repeat=2):
        if gcd(a,b)!=1:continue
        for t,p,q,s,r in product(range(1,min(a,b)-1),range(2),range(2),
                                  (1,-1),(1,-1)):
            try:B=M.Board(a,b,t,p,q,s,r)
            except ValueError:continue
            if B.W*B.H>730:continue
            Q=exact(B);ans=M.attained(B)
            if ans is not None:assert ans==(Q is not None),(B,ans)
            stat['exact boards']+=1
            stat['inconclusive']+=ans is None
            stat['negative']+=Q is None
            if Q is not None:corresponding(B,B.formal(),Q)
    print('exact',dict(stat),flush=True)

def predecessor():
    for a,b in product(range(3,29),repeat=2):
        if gcd(a,b)!=1:continue
        for t in {1,min(a,b)-2,2,3,4}:
            for s,r in product((1,-1),repeat=2):
                try:B=M.Board(a,b,t,1,1,s,r)
                except ValueError:continue
                T=B.formal()
                f=M.Change(B,T)
                for xy in (0,1):
                    for z in [0,B.W if not xy else B.H,*[rng.randrange(B.P) for _ in range(5)]]:
                        assert f.point(z,xy)==brute_point(B,T,z,xy)
                        stat['predecessor comparisons']+=1

def examples():
    B=M.Board(5,7,2,1,1,1,-1)
    T=M.Board(11,7,2,1,1,1,-1)
    R=M.witness(B)
    q=[]
    for j in range(R.n):
        x,y,w,h=R.tile(j)
        q.append(M.Grid(x,y,x+w,y+h,w,h))
    old=M.transport(B,B,q);new=M.transport(B,T,old)
    f=M.Change(B,T)
    assert len(old)==len(new)==25
    cuts={z for g in old for z in (g.x,g.u)}
    assert {21,30}<=cuts and (f.point(21),f.point(30))==(56,44)
    print('opening',B.W,B.H,B.n,T.W,T.H,T.n,paint(B,old),paint(T,new))
    corresponding(B,T,q)
    for G in (q+q[:1],q[1:],q[:1]+[M.Grid(1,0,2,3,1,1)]):
        try:M.transport(B,T,G)
        except ValueError:stat['rejected lists']+=1
        else:raise AssertionError('invalid list accepted')
    for t in (20,100,2**130):
        B=M.Board(t+5,t+3,t,2,t//2+2)
        assert M.attained(B) and B.sign<0 and (t-1)//2>2
        R=M.witness(B)
        for k in (0,B.n//2,B.n-1):
            x,y,w,h=R.tile(k)
            assert 0<=x<=B.W-w and 0<=y<=B.H-h and {w,h}=={B.a,B.b}
        stat['thin frame boards']+=1

if __name__=='__main__':
    examples();scan();predecessor()
    print('PASS',dict(stat))
