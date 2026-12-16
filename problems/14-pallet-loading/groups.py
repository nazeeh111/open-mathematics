"""Group Euclidean cuts, and keep track of both signs of a prefix change.

The tests work without expansion. The two indexed classes additionally give
access to one transition and to one occurrence of a grid or a gap within it.
Only panel_replay.replay visits the full list on small test inputs.
"""
from dataclasses import dataclass
from math import gcd

from bands import Bands
from cyclic import normalized
from large import BUDGET, Step, x, y
from one_tile import _closest
from staircase import ProductPlan, _signs, families, minimum_board
from weights import slopes


def _runs(a,b,R,T,d,e):
    """Return the two multiplicities, quotient, capacity and selected sign."""
    p=a*b
    while R and T:
        if R<=T:
            u,v,m,q=a,b,R,T//R
        else:
            u,v,m,q=b,a,T,R//T
        N=u*(m*d*pow(u,-1,v)%v)
        C=u*(m*e*pow(u,-1,v)%v)-m*e
        pos,neg=max(N,C),max(p-N,p-C)
        yield R,T,q,p//min(pos,neg),pos<=neg
        if R<=T:
            T-=q*R
        else:
            R-=q*T


@dataclass(frozen=True)
class Local:
    """One complete directed rectangle, described in staircase coordinates."""
    z: Bands
    transpose: bool

    @property
    def board(self):
        p=self.z.a*self.z.b
        w,h=minimum_board(self.z)
        if max(w,h)>2*p or w%p==0 or h%p==0:
            raise ArithmeticError("patch exceeds the allocated move")
        return 2*p+w%p,2*p+h%p

    @property
    def residues(self):
        p=self.z.a*self.z.b
        w,h=self.board
        return (h%p,w%p) if self.transpose else (w%p,h%p)

    def grid_at(self,index):
        if index<0:
            raise IndexError(index)
        for group in families(self.z,*self.board):
            if index<group.count:
                return group.get(index,self.transpose)
            index-=group.count
        raise IndexError(index)

    def gap_at(self,index):
        z=self.z
        if not 0<=index<z.T:
            raise IndexError(index)
        _,h=self.board
        X=(index+1)*z.N-z.d
        Y=h-index*z.C-z.M
        w,t=z.d,z.M-z.C
        return (Y,X,t,w) if self.transpose else (X,Y,w,t)

    def draw(self,out,left,bottom):
        """Finite replay only. Coordinates are reflected as in panel_replay."""
        for i in range(3*self.z.T+1):
            g=self.grid_at(i)
            out.rectangle(left+g.x,bottom+g.y,g.w*g.columns,g.h*g.rows)
        for i in range(self.z.T):
            X,Y,w,h=self.gap_at(i)
            y0=out.plan.H-bottom-Y-h if out.turned else bottom+Y
            out.holes.append((left+X,y0,w,h))


@dataclass(frozen=True)
class GroupStep(Step):
    local: Local

    def reflect(self,transpose=False):
        other=super().reflect(transpose)
        patch=Local(self.local.z,self.local.transpose!=transpose)
        return GroupStep(other.before,other.after,other.g,other.c,other.d,patch)


class GroupPlan(ProductPlan):
    """The same lifted states as ProductPlan, taking whole groups at a time."""
    def __init__(self,W,H,a,b):
        if not (W>=H>0 and 2<=a<b and gcd(a,b)==1):
            raise ValueError("expected W>=H>0 and normalized 2<=a<b")
        self.W,self.H,self.a,self.b=W,H,a,b
        self.first,self.last=x(W)+y(H),y(H)+x(W)
        best=None
        for r,s,pa in _signs(W,H,a):
            for u,v,pb in _signs(W,H,b):
                if not r*s or r*s!=u*v:
                    raise ValueError("unequal or zero products")
                d=gcd(r,u)
                R,T=r//d,u//d
                e=s//T
                runs=tuple(_runs(a,b,R,T,d,e))
                cost=sum((q+h-1)//h for _,_,q,h,_ in runs)
                if best is None or cost<best:
                    best=self.count=cost
                    self.expanded_count=sum(row[2] for row in runs)
                    self.pa,self.pb,self.d,self.e,self.k=pa,pb,d,e,r*s
                    self.R,self.T,self.runs=R,T,runs

    def step(self,index,turned=False):
        if not 0<=index<self.count:
            raise IndexError(index)
        k=index
        for i,j,q,h,direct in self.runs:
            groups=(q+h-1)//h
            if k>=groups:
                k-=groups
                continue
            lower=i<=j
            m=min(i,j)
            u,v=(self.a,self.b) if lower else (self.b,self.a)
            delta,eta=m*self.d,m*self.e
            l=min(h,q-k*h)
            if lower:
                j-=k*h*m
            else:
                i-=k*h*m
            before,g,r=self._at(i,j)
            first,second=(g,r) if lower else (r,g)
            if lower:
                j-=l*m
            else:
                i-=l*m
            second+=x((j if lower else i)*self.d)
            if direct:
                first+=x(delta)+y(l*eta)
            else:
                second+=x(l*delta)+y(eta)
                u,v,delta,eta=v,u,eta,delta
            M=u*(eta*pow(u,-1,v)%v)
            patch=Local(Bands(u,v,1,l,delta,M,M-eta),not direct)
            g,r=(first,second) if lower else (second,first)
            c,f=patch.residues
            after=self._at(i,j)[0] if i and j else self.last
            t=GroupStep(before if index else self.first,after,self._lift(g,r),c,f,patch)
            return t.reflect() if turned else t
        raise ArithmeticError("incomplete sequence")


def grouped_threshold(W,H,a,b):
    """Sufficient for the simultaneous positive minimum with sorted tile sides."""
    if min(W,H)<BUDGET*a*b:
        return False
    try:
        z=GroupPlan(max(W,H),min(W,H),a,b)
    except ValueError:
        return False
    return W*H>=z.count*(BUDGET*a*b)**2


def drift_bound(W,H,a,b,n,lag):
    """Lower bound on the number of width-b tiles on the stated promise."""
    W,H,a,b,_=normalized(W,H,a,b,n)
    r,s,u,v=W%a,H%a,W%b,H%b
    if (not 0<W*H-n*a*b==r*s==u*v or r+s>=a or u+v>=b
            or type(lag) is not int or not r<=lag<u):
        raise ValueError("requires unique positive high products and r<=lag<u")
    D=_closest(a,pow(b,-1,a),lag-r+1,lag+r-1)
    (x,y),_=slopes(b,a,v)
    bound=((x+y)*((u-1)//lag)*v*D-abs(x-y)*v*((W-1)//b))/2
    return max(0,-(-bound.numerator//bound.denominator))


def drift_exclusion(A,B,a,b,n):
    """Try three lags and combine orientation bounds on both axes."""
    W,H,a,b,_=normalized(A,B,a,b,n)
    def lower(w,h,x,y):
        r,u=w%x,w%y
        if not 0<r<u:
            return 0
        try:
            return max(drift_bound(w,h,x,y,n,l) for l in {r,min(2*r,u-1),u-1})
        except ValueError:
            return 0
    return (max(lower(W,H,a,b),lower(H,W,b,a))+
            max(lower(W,H,b,a),lower(H,W,a,b))>n)
