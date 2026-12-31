"""The other side of the inverse midpoint. Only the stated partial tests apply."""
from half_reader import Optimum,extensions
from diagonal_reader import limit,Reader
from math import gcd


def negative(a,b,t,p,q):
    if min(p,q)<0 or not 1<=t<min(a,b)-1 or gcd(a,b)!=1:
        raise ValueError('Outside the normalized residue family.')
    u=pow(b,-1,a)
    z=(u*b-1)//a
    if not (0<t*(a-2*u)<a and 0<t*(b-2*z)<b):
        raise ValueError('Negative displacements required.')
    N,C=b*u,a*z
    w=N+a*(t*z%b)
    h=C+b*(t*u%a)
    return N,C,w,h


def floor_test(a,b,t,p,q):
    """True means attained, False impossible, None unresolved here."""
    negative(a,b,t,p,q)
    r,e=divmod(t,2)
    if min(p,q)>=(t-1)//2:
        return True
    if min(p,q)==0 or r>limit(p+1-e,q+1-e,e):
        return False
    if min(p,q)>=3 and (t-1)//2<=limit(p-2,q-2,1):
        return True
    return None


def frame(a,b,C,N,W,H):
    return [(W,0,W+C,H+1,a,b),(0,H,W-1,H+N,a,b),
            (W-1,H+1,W+C,H+N,b,a)]


class PartialPacking:
    """Supply a certified count whenever a construction is available.

    decision describes the area count. n and kind describe the packing
    built here, or are None if no construction applies. optimum is set
    only when that packing attains a proved upper bound.
    """
    def __init__(self,a,b,t,p,q):
        N,C,w,h=negative(a,b,t,p,q)
        P=a*b
        self.a,self.b,self.t,self.N,self.C=a,b,t,N,C
        self.W,self.H=w+p*P,h+q*P
        self.floor=self.W*self.H//P
        self.decision=floor_test(a,b,t,p,q)
        self.n=self.kind=self.optimum=None
        self.grids=[]
        self.inner=None
        self.n0=0
        s=(t-1)//2
        k=2*s+1
        def add(x,y,u,z,hor):
            if x<u and y<z:
                self.grids.append((x,y,u,z,b,a) if hor else (x,y,u,z,a,b))
        if min(p,q)>=s:
            self.kind='diagonal'
            W,H=(t+1)*C+1,(t+1)*N-1
            self.n0=(t+1)**2*(N//b)*(C//a)
            self.grids=extensions(a,b,C,N,W,H,self.W,self.H)
        elif self.decision:
            self.kind='inner'
            N,C,w,h=negative(a,b,k,p,q)
            self.inner=Optimum(b,a,k,q-2,p-2)
            assert self.inner.area and self.inner.W==q*P-h and self.inner.H==p*P-w
            self.n0=self.inner.n
            self.left,self.bottom=w,h
            add(0,0,p*P,C,1)
            add(0,C,p*P,h,0)
            add(w,q*P,w+p*P,q*P+C,1)
            add(w,q*P+C,w+p*P,q*P+h,0)
            add(0,h,N,h+q*P,1)
            add(N,h,w,h+q*P,0)
            add(p*P,0,p*P+N,q*P,1)
            add(p*P+N,0,p*P+w,q*P,0)
            if not t%2:
                self.grids+=frame(a,b,C,N,w+p*P,h+q*P)
        else:
            N,C,w,h=negative(a,b,k,p,q)
            d,f=w-N,h-C
            extra=False
            if s==1:
                add(0,0,N,d,1)
                add(N,0,w,f,0)
                add(0,f-1,d,h,0)
                add(d,f,w,h,1)
                extra=k<t
            elif q or (t%2==0 and p):
                if q:
                    h+=P
                    x,y=N,f+P
                    extra=k<t
                else:
                    N,C,w,h=negative(a,b,t,p,q)
                    d,f=w-N,h-C
                    w+=P
                    x,y=N+P,f
                add(0,0,x,C,1)
                add(d,y,w,h,1)
                add(0,C,d,h,0)
                add(x,0,w,y,0)
                add(d,C,x-1,y-1,0)
            else:
                return
            self.kind='one below'
            if extra:
                self.grids+=frame(a,b,C,N,w,h)
                w,h=w+C,h+N
            self.grids+=extensions(a,b,C,N,w,h,self.W,self.H)
        assert all((u-x)%w1==(z-y)%h1==0 and 0<=x<u<=self.W and 0<=y<z<=self.H
                   for x,y,u,z,w1,h1 in self.grids)
        self.n=self.n0+sum((u-x)*(z-y)//P for x,y,u,z,_,_ in self.grids)
        assert self.n==self.floor-int(self.decision is not True)
        upper=self.floor-int(self.decision is False)
        if self.n==upper:
            self.optimum=self.n

    def tile(self,k):
        if self.n is None or not 0<=k<self.n:
            raise IndexError(k)
        if k<self.n0:
            if self.inner:
                x,y,w,h=self.inner.tile(k)
                return self.left+y,self.bottom+x,h,w
            N,C,a,b=self.N,self.C,self.a,self.b
            cell,k=divmod(k,(N//b)*(C//a))
            j,i=divmod(cell,self.t+1)
            if i==j:
                return Reader.grid((i*C,j*N,i*C+N,j*N+C,b,a),k)
            x,y=i*C+int(i>j),j*N-int(j>i)
            return Reader.grid((x,y,x+C,y+N,a,b),k)
        k-=self.n0
        for g in self.grids:
            x,y,u,z,w,h=g
            n=(u-x)*(z-y)//(w*h)
            if k<n:
                return Reader.grid(g,k)
            k-=n
        raise AssertionError(k)
