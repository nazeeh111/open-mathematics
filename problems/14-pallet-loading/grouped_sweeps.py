"""Two passes with neighboring stages joined when a positive group is absent.

All lengths are in gcd-normalized units, in the indicated wall order.
Order 0 uses just one stage. Orders 1 and -1 use the larger balanced
drops first and last respectively, followed by the stated joins.
"""
from dataclasses import dataclass

from cyclic import normalized
from interlaced_columns import _ceil, _debt, _grid, _groups, _index
from linear_sweeps import _problem
from thin import floor_sum


@dataclass(frozen=True)
class Plan:
    order: int
    count: int


def _ge(length,L,slope,start,minimum):
    """Count the terms of a modular progression at or above minimum."""
    if minimum<=0:
        return length
    if minimum>=L:
        return 0
    return floor_sum(length,L,slope,start+L-minimum)-floor_sum(length,L,slope,start)


class Stages:
    def __init__(self,t,order):
        self.t=t
        self.raw=((1,t.n),) if order==0 else _groups(t,order)
        self.s=self.loss=0
        n=t.n
        for length,drop in self.raw:
            start=-n*t.tau
            slope=drop*t.tau
            active=max(0,t.L-slope)
            keep=_ge(length,t.L,slope,start,active)
            base=max(0,_ceil(slope-t.F,t.b))
            cutoff=base*t.b-slope+t.F+1
            self.s+=keep
            self.loss+=keep*base+_ge(length,t.L,slope,start,max(active,cutoff))
            n-=length*drop
        if n or not 1<=self.s<=t.h:
            raise ArithmeticError("invalid number of active stages")

    def prefix(self,j):
        """Active stages among the first j original drops, and n remaining."""
        t=self.t
        kept=0
        n=t.n
        for length,drop in self.raw:
            size=min(j,length)
            old=n
            n-=drop*size
            # Within one constant stretch either every ceiling falls, or
            # each falls by at most one. In the second case telescope.
            kept+=min(size,_ceil(old*t.tau,t.L)-_ceil(n*t.tau,t.L))
            j-=size
        return kept,n

    def left(self,i):
        """Suffix lengths immediately before compressed stage i."""
        t=self.t
        if i==0:
            return t.q,t.n
        if i==self.s+1:
            return 0,0
        if i==1:
            n=t.n
        else:
            lo,hi=0,sum(length for length,_ in self.raw)
            while hi-lo>1:
                mid=(lo+hi)//2
                if self.prefix(mid)[0]>=i-1:
                    hi=mid
                else:
                    lo=mid
            n=self.prefix(hi)[1]
        return _ceil(n*t.tau,t.L),n


def plans(A,B,u,v):
    """Return the three certified counts, or an empty tuple when unavailable."""
    t=_problem(A,B,u,v)
    if not t or not t.h:
        return ()
    J=-t.delta*pow(t.b,-1,t.a)%t.a
    if t.Q<(t.q+t.n+1)*J+1:
        return ()
    top=t.upper-(_debt(t)-t.excess)//t.a
    return tuple(Plan(i,top-Stages(t,i).loss) for i in (0,1,-1))


def verify(A,B,u,v,N,plan):
    """Recompute an arithmetic certificate without constructing any grids."""
    normalized(A,B,u,v,N)
    return (type(plan) is Plan and type(plan.order) is int
            and type(plan.count) is int and N<=plan.count
            and plan in plans(A,B,u,v))


class GroupedReader:
    """Flat grid indices for the grouped construction, with empty slots."""
    def __init__(self,A,B,u,v,plan):
        if not verify(A,B,u,v,1,plan):
            raise ValueError("invalid grouped certificate")
        t=self.t=_problem(A,B,u,v)
        self.plan=plan
        self.stages=Stages(t,plan.order)
        self.count=plan.count
        self.s=self.stages.s
        self.T=t.q+t.n
        self.P=(t.h-self.s)*t.a
        self.K=max(t.k,t.z)
        self.S=min(t.k,t.z)
        self.down=t.k>=t.z
        self.J=-t.delta*pow(t.b,-1,t.a)%t.a
        self.A=t.k*t.b+t.L
        self.B=t.z*t.b-t.tau
        self.initial=0 if self.down else self.K*t.b
        self.middle=self.K*t.b if self.down else 0
        self.final=(self.K-self.S if self.down else self.S)*t.b
        self.frames=1
        self.slots=1+2*self.s+5*self.T+3

    def _margin(self,i,opening):
        t=self.t
        q,n=self.stages.left(i)
        if opening:
            width=t.a if i else self.P
            x=self.P+(i-1)*t.a if i else 0
            y=self.initial+t.U-q*self.A-n*self.B
            count=t.k*q+t.z*n
        else:
            width=t.a
            x=t.Q*t.b+self.P+(i-1)*t.a+t.delta
            y=self.final
            q,n=t.q-q,t.n-self.stages.left(i+1)[1]
            count=t.k*q+t.z*n-max(0,_ceil(n*t.tau-q*t.L,t.b))
        return _grid(x,y,t.a,t.b,x+width,count)

    def _group(self,l):
        """Return stage, sign and numbers of preceding groups by type."""
        lo,hi=0,self.s+1
        while hi-lo>1:
            i=(lo+hi)//2
            if self.T-sum(self.stages.left(i))<=l:
                lo=i
            else:
                hi=i
        q,n=self.stages.left(lo)
        offset=l-(self.T-q-n)
        neg=n-self.stages.left(lo+1)[1]
        return lo,offset>=neg,self.t.q-q+max(0,offset-neg),self.t.n-n+min(neg,offset)

    def _cuts(self,l):
        """Two pairs of cuts, old horizontal end then new start."""
        t=self.t
        i,positive,A,B=self._group(l)
        w=self.P+i*t.a
        stride=self.J*t.b
        if self.down:
            x=w+(t.q-A)*stride
            y=w+(t.q+B+1)*stride
            return ((x,x+t.delta,y+t.delta,y+t.delta) if positive else
                    (x,x,y,y+t.delta-t.a))
        x=w+B*stride
        y=w+(self.T-A)*stride
        if positive:
            return x,x,y,y+t.delta
        x+=stride
        y+=stride+t.delta-t.a
        return x,x+t.delta-t.a,y,y

    def _run(self,l,r):
        t=self.t
        i,positive,A,B=self._group(l)
        h=self.A if positive else self.B
        w=self.P+i*t.a
        shift=t.delta-(0 if positive else t.a)
        y=A*self.A+B*self.B
        x1,x2,x3,x4=self._cuts(l)
        if r==0:
            return _grid(w,y+self.initial,t.b,t.a,x1,h//t.a)
        if r==1:
            return _grid(x2,y+self.middle,t.b,t.a,x3,h//t.a)
        if r==2:
            return _grid(x4,y+self.final,t.b,t.a,t.Q*t.b+w+shift,h//t.a)
        direction=-1 if self.down else 1
        if r==3:
            prev=l-direction
            start=self._cuts(prev)[0] if 0<=prev<self.T else 0
            return _grid(start,y+(h if self.down else 0),t.a,t.b,x2,self.K)
        prev=l+direction
        start=self._cuts(prev)[2] if 0<=prev<self.T else x1
        level=y+((self.K-self.S)*t.b if self.down else h)
        return _grid(start,level,t.a,t.b,x4,self.S)

    def _finish(self,j):
        t=self.t
        first=self._cuts(0 if self.down else self.T-1)[0]
        second=self._cuts(self.T-1 if self.down else 0)[2]
        if self.down:
            top=((first,0,self.K-self.S),
                 (second,t.U+(self.K-self.S)*t.b,self.S))
        else:
            top=((first,t.U+self.S*t.b,self.K-self.S),(second,0,self.S))
        x,y,rows=(*top,(0,t.U+self.K*t.b,t.beta-self.K))[j]
        return _grid(x,y,t.a,t.b,t.W-(t.W-x)%t.a,rows)

    def parts(self,i):
        _index(i,1)
        return self.slots

    def runs(self,i,j):
        _index(j,self.parts(i))
        return 1

    def grid_at(self,i,j,r=0):
        _index(r,self.runs(i,j))
        if j<1+2*self.s:
            return self._margin(j if j<=self.s else j-self.s,j<=self.s)
        j-=1+2*self.s
        if j<5*self.T:
            return self._run(*divmod(j,5))
        return self._finish(j-5*self.T)
