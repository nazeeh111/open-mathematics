"""Independent finite checks. Run with Python 3.10+ and assertions enabled."""
from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter
from math import gcd
from mesh_bound import inspect,grids,instance,tile,decide,rational,rational_grids

if not __debug__:
    raise RuntimeError("Enable assertions for this replay")
counts=Counter()


def physical(W,H,a,b,n,blocks,literal=False):
    """Check only dimensions, count and geometry. Each block is fully tiled."""
    rect=[]
    total=0
    for x,y,w,h,m,r in blocks:
        assert (w,h) in ((a,b),(b,a)) and min(m,r)>0
        X,Y=x+w*m,y+h*r
        assert 0<=x<X<=W and 0<=y<Y<=H
        rect.append((x,X,y,Y))
        total+=m*r
    assert total==n
    # Integrate the disjoint vertical intervals in each open abscissa slab.
    ends=sorted({x for x,X,y,Y in rect}|{X for x,X,y,Y in rect})
    mass=0
    for x,X in zip(ends,ends[1:]):
        low=0
        for y,Y in sorted((y,Y) for l,r,y,Y in rect if l<=x<r):
            assert y>=low
            mass+=(X-x)*(Y-y)
            low=Y
    assert mass==n*a*b
    if literal:
        cells=set()
        for x,y,w,h,m,r in blocks:
            for i,j in product(range(m),range(r)):
                for q,s in product(range(x+w*i,x+w*(i+1)),range(y+h*j,y+h*(j+1))):
                    assert (q,s) not in cells
                    cells.add((q,s))
                counts["literal tiles"]+=1
        assert len(cells)==mass
    counts["physical boards"]+=1


def family(k):
    W,H,a,b,N=instance(k)
    j=(a-2)//5
    P=a*b
    assert 48*(j-1)<29*k*k<=48*j and gcd(a,b)==1
    assert W*H-N*P==5*j==a-2
    assert b==a+5 and W%a==1 and H%b==b-1
    for z in (W,H):
        A=z*pow(a,-1,b)%b
        B=z*pow(b,-1,a)%a
        assert z==a*A+b*B+k*P
    h,ell=2*j+1,2*j+3
    assert b*h-a*ell==1
    assert 5*j*h==2*j*a+j and 5*j*ell==2*j*b+j
    # Work in integer anchor units without constructing any mesh points.
    width=(W-1)//a
    height=(H+1)//b
    X=(width-b+ell)//(b-2*ell)+7
    Y=(height-a+h)//(a-2*h)+7
    assert 21*(2*j-k)>X*Y
    assert max(X,Y)*1000<5001*k+10000
    old=inspect(W,H,a,b)
    assert (old["D"],old["B"],old["C"])==(2*j-k,0,0)
    assert old["demand"]==21*(2*j-k) and old["capacity"]==X*Y
    assert old["m"]==2*j and old["p"]==old["q"]==k
    assert old["excluded"]
    blocks=grids(k)
    for g in (1,7):
        board=(g*W+g-1,g*H+g//2,g*a,g*b)
        scaled=tuple((g*x,g*y,g*s,g*t,n,r) for x,y,s,t,n,r in blocks)
        for swap in (False,True):
            A,B,s,t=board
            G=scaled
            if swap:
                A,B,s,t=B,A,t,s
                G=tuple((y,x,v,u,r,m) for x,y,u,v,m,r in G)
            assert decide(A,B,s,t,N).startswith("NO by lattice")
            assert decide(A,B,s,t,N-1).startswith("YES")
            assert decide(A,B,s,t,N+1).startswith("NO by normalized")
            physical(A,B,s,t,N-1,G)
    i=0
    for x,y,s,t,n,r in blocks:
        for offset in {0,n-1,n*r//2,n*r-1}:
            assert tile(k,i+offset)==(x+(offset%n)*s,y+(offset//n)*t,s,t)
            counts["tile queries"]+=1
        i+=n*r
    assert i==N-1
    for offset in (-1,N-1):
        try:tile(k,offset)
        except IndexError:pass
        else:raise AssertionError("invalid index was accepted")
    if k==512:
        print("k j W H a b N−1",k,j,W,H,a,b,N-1)
        print("lattice demand",21*(2*j-k),"capacity",X*Y)
        print("blocks",blocks)
    counts["family inputs"]+=1


def ball(c):
    return {(i,j) for i in range(-c,c+1) for j in range(abs(i)-c,c-abs(i)+1)}


def contacts(c,d):
    S=ball(c)
    assert len(S)==2*c*c+2*c+1
    J=max(F(c+1,2),c-d+1)
    sides=[]
    for i in range(c,2*c+1):
        for j in range(2*c-i+1):
            if j<c and i<c+d:continue
            common=sum((x-i,y-j) in S for x,y in S)
            formula=((2*c-i+1)**2-j*j+1)//2
            assert common==formula
            counts["contact types"]+=1
            if i+j==2*c and (i-c)%d==0:
                assert j>0 and common==j+1
                w=F(common,2) if j==c else common
                assert w<=J
                sides.append((i,j,w))
                continue
            k=(i-c)//d
            assert 1<=k<=c//d and j<=c-k*d-1
            z=2*c-i-j
            assert z<=c-k*d-j
            extra=min(J,i+2-J) if (i-2*c)%d==0 else 0
            assert common+extra<=F(c*c,2)
            if c==3:assert common+extra<=3
            assert common+extra<=(c-2)*z+2*c-2-F(z*z,2)
            if j>=4:
                assert common+extra<=F((c-1)**2-j*j+1,2)+5
    for (x,y,w),(a,b,v) in product(sides,sides):
        assert abs(x-a)<c and abs(y-b)<c
        i,j=y+b,abs(x-a)
        if i<c+d:continue
        assert i+j<2*c or (i-c)%d!=0
        assert w+v-J<=min(J,i+2-J)
        counts["opposite side pairs"]+=1
    counts["rational meshes"]+=1


def lattice():
    S=ball(3)
    assert len(S)==25
    # The determinant-21 example in an expanding integer window.
    for k in (4,11,40):
        P={(3*i-2*j,3*i+5*j) for i,j in product(range(k),repeat=2)}
        sites={(x+i,y+j) for x,y in P for i,j in S}
        assert len(P)==k*k and len(sites)==21*k*k+4*k
    for c in range(3,31):
        for d in range(2,c):
            if gcd(c,d)==1:contacts(c,d)
    for c in range(6,21):
        assert 7*c*c-26*c+100<=6*c*c
    for c in (21,22,23,99,10**20):
        v=(F(c)-F(1,2))/3
        assert 3*((c-2)*v+2*c-2-v*v/2)<c*c


def rational_families():
    for c in range(3,31):
        for d in range(2,c):
            if gcd(c,d)!=1:continue
            k=2**16
            W,H,a,b,N,j,h,ell=rational(c,d,k)
            t=(c+d)*j
            assert 1<=t<=min(a,b)-2 and W*H-N*a*b==t
            assert b*h-a*ell==1 and 2*h<a and 2*ell<b
            assert (W%a,H%b)==(1,b-1)
            q,r=divmod(c,d)
            D=d*j-k
            assert D>0
            # Native anchor units. Here u=c/d-1/(d*ell), so that
            # beta_x*ell=(ell*r-1)/(d*r), and similarly along y.
            A=(W-1)//a-b+ell
            B=(H+1)//b-a+h
            cap=(A*d*r//(ell*r-1)+2*c+1)*(B*d*r//(h*r-1)+2*c+1)
            demand=(2*c*c+min(c,2*d-1))*D
            assert demand>cap
            for a0,b0,x,y in ((a,b,W,H),(b,a,H,W)):
                info=inspect(x,y,a0,b0,c,d)
                assert info["m"]==d*j and info["D"]==D and info["B"]==info["C"]==0
                assert info["capacity"]==cap and info["demand"]==demand
                assert decide(x,y,a0,b0,N,c,d).startswith("NO by lattice")
                assert decide(x,y,a0,b0,N-1,c,d).startswith("YES")
            physical(W,H,a,b,N-1,rational_grids(c,d,k))
            counts["general family inputs"]+=1
    # The two parameters themselves can be exponentially large.
    # This instance is intentionally verified without building any balls.
    d=2**256
    c=d+1
    k=2**1024
    W,H,a,b,N,j,h,ell=rational(c,d,k)
    assert decide(W,H,a,b,N,c,d)=="NO by lattice inequality"
    assert decide(W,H,a,b,N-1,c,d).startswith("YES")
    physical(W,H,a,b,N-1,rational_grids(c,d,k))
    counts["large mesh"]+=1


def grids_small():
    # Directly attainable area floors. The first unfilled strip is left
    # vacant. Each point of the k-by-l array has the same orientation.
    for a,b in product(range(3,16),repeat=2):
        if gcd(a,b)!=1:continue
        for w,h in product(range(1,5),repeat=2):
            W,H=w*a+1,h*b+1
            if W*H//(a*b)!=w*h:continue
            assert not inspect(W,H,a,b).get("excluded",False)
            physical(W,H,a,b,w*h,[(0,0,a,b,w,h)],True)
            counts["small area grids"]+=1
    # This fixture has a nonzero residual with the signed wall conditions.
    # All eight blocks are enumerated tile by tile.
    small=((0,0,4,3,4,1),(16,0,3,4,1,4),
           (0,3,3,4,1,4),(3,16,4,3,4,1),
           (3,3,4,3,1,3),(3,12,3,4,1,1),
           (7,3,3,4,3,2),(7,12,3,4,3,1))
    physical(19,19,3,4,29,small,True)
    W,H,a,b,N,j,h,ell=rational(3,2,1)
    assert (W,H,a,b,N,j)==(127,131,7,12,198,1)
    physical(W,H,a,b,N-1,rational_grids(3,2,1),True)


if __name__=="__main__":
    lattice()
    grids_small()
    rational_families()
    for k in [*range(512,576),1000,2**16,2**64,2**256,2**1024,2**8192]:
        family(k)
    print(dict(counts))
    print("PASS")
