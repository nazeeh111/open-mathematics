"""Exact decisions by lifting a residue schedule through many levels.

Call decide(A,B,a,b,n) on the original five positive integers. It returns
a Plan for YES, False for NO, or None outside the test. With fractional=True
only strict products are used to exclude fractional weight. A Plan certifies
actual tiles. Its two-bit code is decoded by read. Indices start at one.
"""

from fractions import Fraction
from math import gcd

import crossing_times as times


def _natural(x):
    return type(x) is int and x>0


def _exact(t):
    if t.denominator != 1:
        raise ArithmeticError("nonintegral level")
    return int(t)


class Table:
    """Access the R by T crossing table using at most four rows per block."""

    def __init__(self,z,h,d,m):
        if (not all(_natural(i) for i in (z,h,d)) or type(m) is not int or m<0
                or gcd(z,h)!=1 or not 3*h<z):
            raise ValueError("invalid parameters")
        self.l=Fraction((d*z+1)//2,d)
        if z-self.l>2*h+1 or (m*self.l).denominator!=1:
            raise ValueError("not in the lifted family")
        self.z,self.h,self.d,self.m=z,h,d,m
        self.D=z-h
        self.R=2*z-h
        self.q=m*self.D+3
        self.T=self.q*self.R-z

    def total(self,k):
        """Sum of the partially completed offsets after k blocks."""
        if type(k) is not int or not 0<=k<=self.z:
            raise IndexError(k)
        if k==0 or k==self.z:
            return 0
        lo=self.h+1
        return lo+(-k*self.h-lo)%self.z

    def state(self,k):
        s=self.total(k)
        if s<self.D:
            return 0,s
        if s<self.z:
            return s-self.l,self.l
        return self.l,s-self.l

    def start(self,k):
        """Number of columns before block k, for 0<=k<=z."""
        s=self.total(k)
        a,_=self.state(k)
        complete=(k*self.R-s)//self.z
        levels=0 if not s else 1 if not a else 3+_exact(self.m*a)
        return (complete*self.T-s)//self.R+levels

    def block(self,k):
        """First active row (zero based), initial sums and repeated column lists."""
        if type(k) is not int or not 0<=k<self.z:
            raise IndexError(k)
        z,h,R,m,q=self.z,self.h,self.R,self.m,self.q
        s=self.total(k)
        a,b=self.state(k)
        old_b=2+_exact(m*a) if a else int(b>0)
        if z<s<z+h:
            t=s-h-self.l
            enter=(0,0,a,b)
            old=(0,0,1,old_b)
            leave=(t,self.l,z,z)
            middle=2+_exact(m*t)
            new=(1,middle,middle,q)
        else:
            t=self.state(k+1)[0] if s<=2*h else b-h
            enter=(0,a,b)
            old=(0,int(a>0),old_b)
            leave=(a+t,b+self.D-t,z)
            new=(1,2+_exact(m*t),q)
        n=len(old)
        first=R-(k*R-s)//z-n
        initial=tuple(old[i]*R-enter[i] for i in range(n))
        tokens=[]

        def singles(indices,begin,end):
            # Each row i takes part at all levels begin[i] <= w < end[i].
            cuts=sorted({u for i in indices for u in (begin[i],end[i])})
            for l,r in zip(cuts,cuts[1:]):
                active=[i for i in indices if begin[i]<=l<end[i]]
                if active:
                    columns=tuple(tuple(R if i==j else 0 for j in range(n))
                                  for i in active)
                    tokens.append((r-l,columns))

        for level in sorted(set(old),reverse=True):
            indices=[i for i in range(n) if old[i]==level]
            singles(indices,(level+1,)*n,new)
        partial=0
        for i in range(n-1):
            partial+=leave[i]-enter[i]
            v=[0]*n
            v[i],v[i+1]=R-partial,partial
            tokens.append((1,(tuple(v),)))
        indices=[i for i in range(n) if leave[i]==z]
        singles(indices,tuple(w+1 for w in new),(q+1,)*n)
        return first,initial,tuple(tokens)

    def cell(self,i,j):
        """Return entry, exclusive row and column sums, layer and offset."""
        if not (_natural(i) and _natural(j) and i<=self.R and j<=self.T):
            raise IndexError((i,j))
        k=times._first(0,self.z,lambda v:self.start(v+1)>=j)
        first,initial,tokens=self.block(k)
        row=i-1-first
        if row<0:
            return 0,0,0,0,0
        if row>=len(initial):
            return 0,self.T,self.R,self.q+1,self.z
        P=initial[row]
        col=j-1-self.start(k)
        for count,pattern in tokens:
            step=sum(v[row] for v in pattern)
            if col>=count*len(pattern):
                col-=count*len(pattern)
                P+=count*step
                continue
            copies,index=divmod(col,len(pattern))
            P+=copies*step+sum(v[row] for v in pattern[:index])
            v=pattern[index]
            Q=sum(v[:row])
            h=P+Q+v[row]
            layer=-(-h//self.R)
            return v[row],P,Q,layer,layer*self.R-h
        raise ArithmeticError("inconsistent block length")


def _table(p):
    q=-(-p.T//p.R)
    z=q*p.R-p.T
    h=2*z-p.R
    if not 0<3*h<z or q<3:
        return None
    m,rem=divmod(q-3,z-h)
    if rem:
        return None
    try:
        return Table(z,h,p.d,m)
    except ValueError:
        return None


class _Layout(times._BlockPacking):
    def __init__(self,plan):
        super().__init__(plan)
        self.table=_table(plan)


class Plan(times.Certificate):
    __slots__=()

    def layout(self):
        return _Layout(self)


def decide(A,B,a,b,n,*,fractional=False):
    if not times._inputs(A,B,a,b,n) or type(fractional) is not bool:
        raise ValueError("five positive integers and optional Boolean required")
    for p,strict in times._plans(A,B,a,b,n):
        t=_table(p)
        if t is None:
            continue
        step=p.a*p.b-p.d*p.R*p.Z
        if (t.m*t.l+1)*step>=t.l*p.d*p.Z:
            return Plan(*p[:-1],"lift")
        if strict or not fractional:
            return False
    return None


def verify(A,B,a,b,n,plan):
    if (not times._inputs(A,B,a,b,n) or type(plan) is not Plan or len(plan)!=14
            or any(type(v) is not int for v in plan[:12])
            or type(plan.transpose) is not bool or type(plan.method) is not str):
        return False
    return plan==decide(A,B,a,b,n)


def encode(A,B,a,b,n,plan):
    if not verify(A,B,a,b,n,plan):
        raise ValueError("invalid plan")
    return str(int(plan.transpose))+str(int(plan.a*plan.scale!=a))


def read(A,B,a,b,n,bits):
    """Accept only the canonical pair of wall and tile permutation bits."""
    if (not times._inputs(A,B,a,b,n) or type(bits) is not str
            or len(bits)!=2 or set(bits)-{"0","1"}):
        return None
    p=decide(A,B,a,b,n)
    if not p or bits!=encode(A,B,a,b,n,p):
        return None
    return p
