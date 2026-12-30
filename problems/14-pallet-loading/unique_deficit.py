"""The larger-waste unique-height criterion, using Python 3.10+.

The public solve() accepts the original five positive binary integers.
It returns None for an impossible instance on the stated domain,
or an indexable grid family for a positive instance. Outside the
hypotheses it raises ValueError. No unknown case is declared negative.
"""

from math import gcd
from typing import NamedTuple


class Family(NamedTuple):
    """An indexed description. The optional extension strip has two grids."""
    a: int
    b: int
    g: int
    m: int
    N: int
    D: int
    M: int
    C: int
    flip: bool
    width: int
    height: int
    U: int
    V: int
    extra: int

    def size(self):
        return 3*self.m+1+2*int(self.extra>0)

    def grid(self,i):
        """Return x,y, total width, total height, tile width, tile height."""
        if type(i) is not int or i<0 or i>=self.size():
            raise IndexError('Grid index out of range')
        m,N,D,M,C=self.m,self.N,self.D,self.M,self.C
        if i<3*m+1:
            if i<=m:
                box=(i*D,i*M,N,C,self.a,self.b)
            elif i<=2*m:
                j=i-m-1
                box=(j*D,j*M+C,D,(m-j)*M,self.b,self.a)
            else:
                j=i-2*m-1
                box=(N+j*D,0,D,(j+1)*M,self.b,self.a)
            if self.flip:
                x,y,w,h,u,v=box
                box=(y,x,h,w,v,u)
        elif i==3*m+1:
            box=(self.width-self.extra,0,self.extra,self.U,self.b,self.a)
        else:
            box=(self.width-self.extra,self.U,self.extra,self.V,self.a,self.b)
        return tuple(z*self.g for z in box)


def solve(A,B,u,v,n):
    """Apply the unique-height criterion under the article's hypotheses."""
    if any(type(z) is not int or z<=0 for z in (A,B,u,v,n)):
        raise ValueError('Five positive integers required.')
    g=gcd(u,v)
    W,H=A//g,B//g
    a,b=u//g,v//g
    p=a*b
    K=W*H-n*p
    if not 0<K<min(a,b):
        raise ValueError('Require 0 < K < min(a,b) after normalization.')

    def product_for(m):
        i,j=W%m,H%m
        signs=[]
        if i*j==K:
            signs.append((1,i,j))
        if (m-i)*(m-j)==K:
            signs.append((-1,m-i,m-j))
        if len(signs)!=1:
            raise ValueError('Need exactly one product of size K per modulus.')
        return signs[0]

    sigma,r,s=product_for(a)
    tau,u,v=product_for(b)
    if r%u and u%r:
        raise ValueError('Require r dividing u or u dividing r.')
    if sigma>0:
        a,b=b,a
        r,u=u,r
        s,v=v,s
        sigma,tau=tau,sigma

    U=a*(H*pow(a,-1,b)%b)
    V=H-U
    if not 0<V<p:
        raise ValueError('Height must admit exactly one filling.')
    if sigma==tau or u*U-r*V!=K:
        return None

    d=gcd(r,u)
    R,T=r//d,u//d
    e=s//T
    M,C=U//R,V//T
    N=a*(d*pow(a,-1,b)%b)
    D=N-d
    base=T*N+R*D
    if W<base:
        return None
    if (W-base)%p or min(N,D,M,C)<=0 or N%a or M%a or D%b or C%b or M-C!=e:
        raise ArithmeticError('Failed divisibility check.')
    flip = R==1 and T>1
    if flip:
        N,D,M,C=M,C,N,D
    return Family(a,b,g,max(R,T),N,D,M,C,flip,W,H,U,V,W-base)
