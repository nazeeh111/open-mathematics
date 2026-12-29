"""Recognize both exact families in Two sweeps and the final sufficient test.

threshold(A,B,u,v) is None outside the recognized families. The three-valued
decide(A,B,u,v,N) distinguishes unknown from a certified negative answer.
All grid coordinates are gcd-normalized and restored to the input wall order.
"""
from dataclasses import dataclass

from cyclic import Grid, normalized
from grouped_sweeps import GroupedReader, plans as grouped_plans
from interlaced_columns import Schedule, _index
from linear_sweeps import Reader, certificates


@dataclass(frozen=True)
class Threshold:
    swapped: bool
    r: int
    beta: int
    excess: int
    h: int
    count: int
    method: str


def _recognize(W,H,a,b,swapped):
    if not 1<a<b<=min(W,H):
        return None
    B,F=divmod(H,b)
    if not F:
        return None
    inverse=pow(b,-1,a)
    beta=H*inverse%a
    m=B-beta
    if not 1<=beta<m<a:
        return None
    r,rem=divmod(m-beta,beta+1)
    tau=b%a
    c=a-(beta+1)*tau
    if (rem or r<2 or c<1 or tau<=(r*r-1)*c
            or F!=tau+(r+1)*c):
        return None

    # Recover the unreduced distance R from the actual remainder D.
    periods,D=divmod(W,b)
    e0=(beta*W+m*D)%a
    if e0+max(0,D+F-b)>=a:
        return None
    crossed,e=divmod(e0,F)
    Q=periods-crossed
    R=D+crossed*b
    h,delta=divmod(R,a)
    if r*a+delta+F>=b or e>=min(c,delta,a-delta):
        return None
    T=2*r+1
    major=(W+(r+1)*delta)%a
    both=(W+T*delta)%a
    if (beta-1)*major+both!=e:
        return None
    J=-delta*inverse%a
    if Q<(T+int(beta>1))*J+1:
        return None
    if h>=r:
        method="sweep" if beta==1 else "paired"
    elif m*delta+beta*(W%a)==a+e:
        method="grids"
    elif beta>=r-1 and Q>=T*J+r:
        method="split"
    elif h>=1:
        method="single_stage" if beta==1 else "grouped"
    else:
        return None
    N,rem=divmod(W*H-R*F-b*e,a*b)
    if rem:
        raise ArithmeticError("invalid excess")
    return Threshold(swapped,r,beta,e,h,N-int(h<r),method)


def threshold(A,B,u,v):
    W,H,a,b,_=normalized(A,B,u,v,1)
    a,b=sorted((a,b))
    return _recognize(W,H,a,b,False) or _recognize(H,W,a,b,True)


def decide(A,B,u,v,N):
    normalized(A,B,u,v,N)
    plan=threshold(A,B,u,v)
    return None if plan is None else N<=plan.count


def verify(A,B,u,v,N,plan):
    """Check a positive certificate. A failed check gives no decision."""
    normalized(A,B,u,v,N)
    return (type(plan) is Threshold and type(plan.swapped) is bool and type(plan.method) is str
            and all(type(x) is int for x in
                    (plan.r,plan.beta,plan.excess,plan.h,plan.count))
            and N<=plan.count and plan==threshold(A,B,u,v))


class ThresholdReader:
    """Retrieve the optimum layout using frame, part and run indices."""
    def __init__(self,A,B,u,v):
        self.plan=p=threshold(A,B,u,v)
        if p is None:
            raise ValueError("outside the sufficient threshold test")
        W,H,a,b,_=normalized(A,B,u,v,1)
        if p.swapped:
            W,H=H,W
        a,b=sorted((a,b))
        extra=p.h-1 if p.method in ("single_stage","grouped") else max(p.h-p.r,0)
        W-=extra*a
        self._strip=Grid(W,0,a,b,extra,H//b) if extra else None
        if p.method in ("grids","sweep","single_stage"):
            self._reader=Schedule(W,H,a,b)
        elif p.method=="grouped":
            cert,=(s for s in grouped_plans(W,H,a,b) if s.order==0)
            self._reader=GroupedReader(W,H,a,b,cert)
        else:
            cert,=(s for s in certificates(W,H,a,b) if s.method==p.method)
            self._reader=Reader(W,H,a,b,cert)
        self.count=p.count
        if self._reader.count+extra*(H//b)!=self.count:
            raise ArithmeticError("threshold and grid count disagree")
        self.frames=self._reader.frames+int(extra>0)

    def parts(self,i):
        _index(i,self.frames)
        if i==self._reader.frames:
            return 1
        return self._reader.parts(i)

    def runs(self,i,j):
        _index(j,self.parts(i))
        if i==self._reader.frames:
            return 1
        return self._reader.runs(i,j)

    def grid_at(self,i,j,r=0):
        _index(r,self.runs(i,j))
        g=(self._strip if i==self._reader.frames else self._reader.grid_at(i,j,r))
        if g is not None and self.plan.swapped:
            return Grid(g.y,g.x,g.h,g.w,g.rows,g.columns)
        return g
