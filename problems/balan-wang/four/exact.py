"""Closed fixed-point intervals, with outward rounding and integer checks."""
from itertools import permutations


SCALE=10**60
RADIUS=10**20  # units of 1/SCALE


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


class Interval:
    __slots__=('lo','hi')

    def __init__(self,lo,hi):
        need(type(lo) is int and type(hi) is int and lo<=hi,'bad integer interval')
        self.lo,self.hi=lo,hi

    def __neg__(self):
        return Interval(-self.hi,-self.lo)

    def __add__(self,other):
        a=interval(other)
        return Interval(self.lo+a.lo,self.hi+a.hi)

    __radd__=__add__

    def __sub__(self,other):
        return self+-other

    def __rsub__(self,other):
        return (-self)+other

    def __mul__(self,other):
        y=interval(other)
        p=[self.lo*y.lo,self.hi*y.lo,self.lo*y.hi,self.hi*y.hi]
        return Interval(min(p)//SCALE,-((-max(p))//SCALE))

    __rmul__=__mul__

    def __truediv__(self,other):
        a=interval(other)
        need(a.lo>0 or a.hi<0,'interval contains zero')
        d=SCALE*SCALE
        return self*Interval(d//a.hi,-((-d)//a.lo))

    def __rtruediv__(self,other):
        return interval(other)/self

    def __abs__(self):
        return Interval(max(0,self.lo,-self.hi),max(-self.lo,self.hi))

    def sign(self):
        need(self.lo>0 or self.hi<0,'sign undetermined')
        return 1 if self.lo>0 else -1


def interval(x):
    if type(x) is int:
        return Interval(x*SCALE,x*SCALE)
    need(isinstance(x,Interval),'exact inputs only')
    return x


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def transpose(a):
    return list(zip(*a,strict=True))


def det(a):
    """Small determinants by the permutation expansion."""
    n=len(a)
    out=0
    for p in permutations(range(n)):
        v=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        for i,j in enumerate(p):
            v=v*a[i][j]
        out=out+v
    return out


def solve(a,b):
    """Interval Gaussian elimination on a square system."""
    c=[list(row)+[w] for row,w in zip(a,b,strict=True)]
    n=len(a)
    for i in range(n):
        j=max(range(i,n),key=lambda r:abs(interval(c[r][i])).lo)
        c[i],c[j]=c[j],c[i]
        p=interval(c[i][i])
        for r in range(i+1,n):
            f=interval(c[r][i])/p
            for l in range(i+1,n+1):
                c[r][l]=c[r][l]-f*c[i][l]
    x=[None]*n
    for i in reversed(range(n)):
        x[i]=(interval(c[i][-1])-dot(c[i][i+1:n],x[i+1:]))/interval(c[i][i])
    return x


def check_pd(a):
    """Remove interval uncertainty by diagonal dominance, then use integer pivots."""
    n=len(a)
    b=[]
    for i in range(n):
        row=[]
        loss=0
        for j in range(n):
            u,v=interval(a[i][j]),interval(a[j][i])
            lo,hi=min(u.lo,v.lo),max(u.hi,v.hi)
            row.append(lo+hi)
            loss+=hi-lo
        row[i]-=loss
        b.append(row)
    prior=1
    while b:
        p=b[0][0]
        need(p>0,'no strict matrix lower bound')
        sub=[]
        for row in b[1:]:
            v=[]
            for x,y in zip(row[1:],b[0][1:],strict=True):
                q,r=divmod(p*x-row[0]*y,prior)
                need(not r,'inexact pivot division')
                v.append(q)
            sub.append(v)
        prior,b=p,sub
