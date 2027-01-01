"""Independent replay for the two-fifths anchor arithmetic."""
from collections import Counter
from itertools import product, combinations, pairwise
from bisect import bisect_left,bisect_right,insort
from random import Random
from fractions import Fraction
from two_fifths import Layout, verify, inspect, decide
from diagonal_packets import Board, Packet
from below_area import certificate

if not __debug__:
    raise RuntimeError('Use assertions in this replay')

stats=Counter()
rng=Random(321625)

def moments(g,R):
    z=Layout(g,R)
    for axis in (z._x,z._y):
        for kind,end in product((False,True),repeat=2):
            actual=[[axis.endpoint(i,j,kind,end) for j in range(g)] for i in range(R)]
            for k in range(36):
                i,j=rng.randrange(R),rng.randrange(g)
                y=actual[i][j]+rng.choice([0,1,-1,rng.randrange(axis.z)])
                lo=rng.randrange(i+1)
                count,total=0,0
                for row in actual[lo:]:
                    for e in row:
                        if e<=y:count+=1;total+=e
                got=axis.moments(y,lo,kind,end)
                assert got==(count,total),(g,R,kind,end,y,i,j,lo,got,count,total)
                stats["moment comparisons"]+=1

def small(g,R,full=False):
    test(g,R)
    B,T,axis1,axis2,t=build(g,R)
    z=Layout(g,R)
    W,H,a,b,N=z.instance
    assert B.N==N and (B.W,B.H,B.a,B.b)==(W,H,a,b)
    assert (B.p,B.q)==(z.p,z.q)
    assert B.X==z._x.size and B.Y==z._y.size
    assert verify(W,H,a,b,N,(g,R))
    assert not verify(W,H,a,b,N+1,(g,R))
    assert not verify(W+1,H,a,b,N,(g,R))
    assert not verify(W,H,a,b,N,(g+15,R))
    assert not inspect(W,H,a,b)["excluded"]
    if full:
        panels=B.panels(T)
        assert sum(u.count for u in panels)==N
        print("independent physical panels",len(panels),flush=True)
        stats["physical envelopes"]+=len(panels)
    box={(w.x,w.y,w.sx,w.sy):w for w in T}
    assert len(box)==len(T)
    s=0
    spans=[]
    while s<z._signed:
        x,y,sx,sy,i=z._box(s)
        assert i==0
        t=box.pop((x,y,sx,sy))
        p=B.panel(t)
        X,Y,U,V=B.span(t)
        spans.append((X,Y,U,V,sx,sy))
        for index in (0,p.count-1,p.count//2):
            assert p.tile(index)==z.tile(s+index)
            stats["signed tile probes"]+=1
        s+=p.count
    assert not box and s==z._signed
    for j in range(220):
        _,r,_,t0,_,_=rng.choice(spans)
        y=min(B.Y,max(0,rng.choice([r,t0,rng.randrange(B.Y)])+rng.choice([0,-1,1])))
        area=sum((u-x)*max(0,min(y,v)-d) for x,d,u,v,_,_ in spans)
        assert z._free(y)==y*B.X-area
        stats["area comparisons"]+=1
    for i in range(128):
        k=rng.choice([0,1,N-s-1,N-s-2]) if i<8 else rng.randrange(N-s)
        x,y,c,d=z.tile(s+k)
        assert (c,d)==(a,b)
        X,F=divmod(x,a)
        Y,G=divmod(y+1,b)
        G=1-G
        assert F in (0,1) and G in (0,1)
        assert 0<=X<B.X and 0<=Y<B.Y
        before=X+Y*B.X
        fx=gy=0
        for l,t1,u,v,sx,sy in spans:
            before-=(u-l)*max(0,min(Y,v)-t1)
            if t1<=Y<v:
                assert X<l or X>=u
                if X>=u:before-=u-l;fx+=sx
            if l<=X<u:
                if Y>=v:gy+=sy
        assert before==k and (F,G)==(fx,gy)
        stats["free tile probes"]+=1
    for k in (-1,N):
        try:z.tile(k)
        except IndexError:pass
        else:raise AssertionError("invalid index accepted")

def giant(bits):
    g=15*2**bits+3
    R=2**bits+1
    z=Layout(g,R)
    W,H,a,b,N=z.instance
    assert verify(W,H,a,b,N,[g,R])
    assert not inspect(W,H,a,b)["excluded"]
    assert W*H-a*b*N==z.t and 24*z.m<25*z.p*z.q
    ks=[0,z._signed-1,N-1]
    if bits<=64:
        ks.extend([z._signed,(N+z._signed)//2,N//2])
    tiles=[z.tile(k) for k in ks]
    for x,y,s,t in tiles:
        assert (s,t) in [(a,b),(b,a)]
        assert 0<=x<x+s<=W and 0<=y<y+t<=H
    for (k,q),(j,p) in combinations(zip(ks,tiles),2):
        if k==j:continue
        x,y,u,v=q
        s,t,w,h=p
        assert x+u<=s or s+w<=x or y+v<=t or t+h<=y
    print("large",bits,N.bit_length(),"turn ratio",float(Fraction(z.m,z.p*z.q)),flush=True)

class Axis:
    def __init__(self,q,R,g,w,rs,K):
        self.q=q
        self.z=(5*q+1)//2
        self.u=self.z-q
        self.gamma=[w*self.z-g*(2*q+r) for r in rs]
        self.total=sum(self.gamma)
        self.d=q+self.total
        self.core=self.d+K*q
        self.size=self.d+self.core
        self.groups=[]
        for r,cut in zip(rs,self.gamma):
            aa=2*q+r
            ee=self.core+sum(self.gamma[:len(self.groups)])
            start=ee-2*r*self.u-(g-1)*aa
            self.groups.append((start,ee,aa,cut))

def build(g,R):
    assert g%3==0 and g%5==3
    w=(4*g+3)//5
    r0=4*(g+R)
    rs=[r0+(R-1-i)*(4*g//3+1) for i in range(R)]
    K=3*rs[0]+4*g
    t=K+1+2*g*sum(5*r-2 for r in rs)
    l=10*t+1
    h=l+2
    x,y=Axis(l,R,g,w,rs,K),Axis(h,R,g,w,rs,K)
    a,b=y.z,x.z
    W,H=a*x.size+1,b*y.size-1
    B=Board(W,H,a,b)
    assert B.t==t and B.U==h and B.Z==l
    T=[]
    def plus(i,j):T.append(Packet(i,j,1,1))
    for k,r in enumerate(rs):
        sx,ex,px,cx=x.groups[k]
        sy,ey,py,cy=y.groups[k]
        for j in range(g):
            dx=sx+j*px
            dy=y.size-ey+(g-1-j)*py
            ax=dx+px+(cx if j==g-1 else 0)
            ay=dy-(cy if j==g-1 else 0)
            for n in range(2*r):T.append(Packet(dx+n*x.u,dy+n*y.u,-1,-1))
            for n in range(3*r-2):plus(ax+n*l,ay+n*h)
        for i in range(w):
            xx=sx+i*b
            yy=sy+i*a
            plus(xx,h)
            T.append(Packet(xx+l,h,-1,1))
            plus(x.size-2*l,y.size-yy-h)
            T.append(Packet(x.size-2*l,y.size-yy-a,1,-1))
    for o in T[:]:
        _,_,u,v=B.span(o)
        T.append(Packet(x.size-u,y.size-v,o.sx,o.sy))
    plus(0,0)
    plus(x.size-l,y.size-h)
    for i in range(K):plus(x.d+i*l,y.d+i*h)
    return B,T,x,y,t

def segments(B,T,along):
    events={}
    for i,z in enumerate(T):
        p,q,u,v=B.span(z)
        if along:p,q,u,v=q,p,v,u
        events.setdefault(q,[]).append((1,p,u,i))
        events.setdefault(v,[]).append((0,p,u,i))
    live=[]
    old=[]
    W,H=(B.Y,B.X) if along else (B.X,B.Y)
    for y in sorted(events):
        for ad,p,u,i in sorted(events[y]):
            if ad:insort(live,(p,u,i))
            else:live.remove((p,u,i))
        if y==H:
            assert not live
            return
        low=0;bit=0
        now=[]
        for p,u,i in live:
            assert p>=low,("overlap",i,p,low)
            assert (T[i].sy if along else T[i].sx)==1-2*bit,("alternation",i,T[i],along,p,u,y)
            now.append((low,p,bit))
            bit=1-bit
            low=u
        assert bit==1
        now.append((low,W,bit))
        i=j=0
        while i<len(old) and j<len(now):
            p,q,b=old[i]
            u,v,a=now[j]
            L,R=max(p,u),min(q,v)
            if L<=R and b!=a:yield L,R,y,a-b
            if q<=v:i+=1
            if v<=q:j+=1
        old=now

class Fenwick:
    def __init__(self,levels):
        self.ys=sorted(set(levels))
        self.data=[0]*(1+len(self.ys))
    def add(self,value,delta):
        k=1+bisect_left(self.ys,value)
        while k<len(self.data):
            self.data[k]+=delta
            k+=k&-k
    def pref(self,value):
        k=bisect_right(self.ys,value)
        ans=0
        while k>0:
            ans+=self.data[k]
            k-=k&-k
        return ans
    def count(self,left,right):return self.pref(right)-self.pref(left-1)

def test(g,R):
    B,T,x,y,t=build(g,R)
    assert sum(z.sx*z.sy for z in T)==t+1
    H=list(segments(B,T,0))
    V=list(segments(B,T,1))
    Ys=[y for _,_,y,_ in H]
    fw={s:Fenwick(Ys) for s in (-1,1)}
    E=[(x,1,L,U,s) for L,U,x,s in V]
    for l,r,y,s in H:E.extend(((l,0,y,y,s),(r,2,y,y,s)))
    holes=0
    for p,mode,l,r,s in sorted(E):
        if mode!=1:fw[s].add(l,1-mode)
        else:
            bad=fw[-s].count(l,r)
            if bad:
                offenders=[(u,v,y,a) for u,v,y,a in H if l<=y<=r and u<=p<=v and a==-s]
                raise AssertionError(("negative corner",p,l,r,s,offenders))
            holes+=fw[s].count(l,r)
    assert holes==t,(holes,t)
    print("PASS",g,R,"packets",len(T),"jumps",len(H),len(V),"holes",holes,"p q",B.p,B.q,"ratio",B.t*B.U//B.a/B.p/B.q,flush=True)


def upper(n):
    j=(17*n*n+31)//32
    a,b=5*j+2,5*j+7
    W=a*(n*b+3*j+3)+1
    H=b*(n*a+3*j+1)-1
    N,t=divmod(W*H,a*b)
    info=inspect(W,H,a,b)
    assert t==5*j and info["D"]==2*j-n and info["B"]==info["C"]==0
    assert info["demand"]==48*(2*j-n)-58*(Fraction(2*j+1,j*(j+1)))*(5*j+1)
    x=Fraction(n*b+3*j+3,j+1)
    y=Fraction(n*a+3*j+1,j)
    assert info["capacity"]==2*x*y+3*(x+y) and info["excluded"]
    for swap,k in product((False,True),(1,7)):
        L,R,u,v=(H,W,b,a) if swap else (W,H,a,b)
        L,R,u,v=k*L+k-1,k*R+k//2,k*u,k*v
        assert decide(L,R,u,v,N)=="NO"
        assert decide(L,R,u,v,N-1)=="YES"
        blocks=certificate(L,R,u,v)
        assert blocks and len(blocks)<=9
        rect=[]
        count=0
        for x0,y0,s,t,m,h in blocks:
            U=x0+s*m
            V=y0+t*h
            assert min(m,h)>0 and 0<=x0<U<=L and 0<=y0<V<=R
            assert (s,t) in [(u,v),(v,u)]
            count+=m*h
            rect.append((x0,y0,U,V))
        for (x1,y1,x2,y2),(x3,y3,x4,y4) in combinations(rect,2):
            assert min(x2,x4)<=max(x1,x3) or min(y2,y4)<=max(y1,y3)
        assert count==N-1
        stats["lower physical boards"]+=1
    if n==1024:print("upper example",W,H,a,b,N-1,flush=True)
    stats["upper examples"]+=1

def split_checks():
    def value(g):
        return 2*g-7+8*int(g<2)
    deficient=[]
    for g,h in combinations(range(80),2):
        if h-g<3:continue
        if value(g)+value(h)<4:deficient.append((g,h))
    assert deficient==[(0,3),(0,4),(2,5),(2,6)]
    for g,h in deficient:
        d=h-g
        charge=4-value(g)-value(h)
        for k in range(41):
            if abs(k-h)<2:continue
            if k==d-3 or (d==4 and k==0):
                # Perpendicular transfer to Q. Compute the actual contact
                # columns of the receiver under Q's bottom edge.
                cols=set(range(3+k,5+k))&set(range(d,d+3))
                if k==d-3:
                    assert cols=={d,d+1}
                    # A purported direct deficit of four at the third
                    # column would meet the original split receiver.
                    Q=set(product(range(d+3,d+6),range(3)))
                    A=set(product(range(3+h,5+h),range(2,4)))
                    assert Q&A
                else:
                    assert cols=={d} and charge==2
            else:
                assert 4*k>=charge
            stats["local links"]+=1
    for n in range(4):
        for gaps in combinations(range(20),n):
            if any(j-i<2 for i,j in pairwise(gaps)):continue
            price=2*sum(gaps)+7*(3-n)-7-sum(value(g) for g in gaps)
            assert price>=6
            if n==0:assert price==14
            stats["no-double lists"]+=1

if __name__=="__main__":
    split_checks()
    for n in [*range(1024,1056),2**64,2**256,2**1024,2**8192]:upper(n)
    for g,R in [(3,1),(3,11),(18,7),(33,41),(78,113),(153,21)]:
        moments(g,R)
    for pair in [(3,1),(3,2),(3,3)]:small(*pair,pair==(3,1))
    test(18,3)
    for bits in (4,16,64,128):giant(bits)
    print(dict(stats))
    print("PASS")
