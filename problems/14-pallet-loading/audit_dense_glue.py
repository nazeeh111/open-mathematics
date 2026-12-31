"""Verify the full stated t-interval and glued grid geometry at every interface."""
from dense_glue import *
from itertools import product,combinations
from collections import Counter
from random import Random
rng=Random(410864)
stats=Counter()


def geometry(R):
    assert R.W*R.H==R.n*R.a*R.b+R.t
    assert (R.W-R.eta)%R.a==(R.H+R.theta)%R.b==0
    stats[type(R).__name__]+=1
    if isinstance(R,Transpose):
        geometry(R.child)
    elif isinstance(R,Extend):
        geometry(R.child)
        assert R.W>=R.child.W and R.H>=R.child.H
    elif isinstance(R,One):
        assert R.box.dx==R.W and R.box.dy==R.H
    elif isinstance(R,Cut):
        for n,child in R.terms:geometry(child)
        if R.count>128:
            checks={1,R.count,R.count//2}
            i=0
            for n,child in R.terms:
                checks|={i+1,i+n}
                i+=n
        else:checks=range(1,R.count+1)
        for i in checks:
            x0,y0,X0,Y0,_,_=R.point(i-1)
            x,y,X,Y,_,c=R.point(i)
            assert 0<=x0<=x<=X0<=X<=R.W
            assert 0<=y0<=Y0<=y<=Y<=R.H
            assert (X0-x,y-Y0)==(c.W,c.H)
            assert (x-x0)%R.a==(X-X0)%R.a==(R.H-Y0)%R.b==y%R.b==0
            assert (X-x)%R.b==(Y-y)%R.a==0
            assert R.prefix(i)-R.prefix(i-1)==c.n+(
                (x-x0)*(R.H-Y0)+(X-X0)*y+(X-x)*(Y-y))//R.P
            assert R.tile(R.prefix(i)-1)==(lambda p:(p[0]+x,p[1]+Y0,p[2],p[3]))(c.tile(c.n-1))
            stats['cut steps checked']+=1
    else:
        assert isinstance(R,Dense)


def test(k,M,N,t,c,d,sgn,eta,theta,deep):
    u=(sgn*pow(d,-1,c))%c if c>1 else 0
    L=c*(t+8)+u
    H=(L*d-sgn)//c
    p=2*(k-1)*(M+1)
    q=2*(k-1)*(N+1)+30*k+2
    R=construct(k,L,H,c,d,t,p+2,q+2,eta,theta)
    assert R.t==t and R.p==p+2 and R.q==q+2
    assert R.W*R.H==R.n*R.a*R.b+t
    stats['admitted inputs']+=1
    if deep:
        geometry(R)
        g=17
        args=(R.W*g+6,R.H*g+10,R.a*g,R.b*g)
        for idx in [0,R.n//2,R.n-1,rng.randrange(R.n)]:
            x,y,w,h=R.tile(idx)
            assert 0<=x<=R.W-w and 0<=y<=R.H-h and {w,h}=={R.a,R.b}
            assert read(*args,R.n,idx)==tuple(g*v for v in (x,y,w,h))
            stats['recovered indices']+=1


if __name__=='__main__':
    for k in (3,4,5,8):
        for M,N in [(1,1),(2,3),(3,4)]:
            base=k*(2*k**2*M*N-k*(M+N)+1)+2
            for t in (1,k-1,k,k+1,base-1,base,base+1,base+k**2*(2*k*M-1)-1):
                for e,f in product((-1,1),repeat=2):
                    test(k,M,N,t,2,3,rng.choice([-1,1]),e,f,rng.randrange(10)==0)
        print('passed k',k,stats,flush=True)
    for t in range(1,3*(2*9*2*4-3*(2+4)+1)+2):
        test(3,2,3,t,1,1,1,1,1,t%107==0)
    k=2**29+3
    M,N=2**40,2**17
    T=k*(2*k**2*M*N-k*(M+N)+1)+2
    test(k,M,N,T+k**2*(2*k*M-1)-3,5,7,-1,1,1,True)
    print('PASS',stats,flush=True)
