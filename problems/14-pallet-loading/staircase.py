"""Euclidean constructions on both dimensions, with no filling-sum restriction."""
from math import gcd

from bands import Bands, Family
from cyclic import _candidates, normalized
from large import BUDGET, Plan, Step, _signed, comm, inverse, x, y


def divisions(R,T):
    """Batched subtractions, resolving a final tie by removing from T."""
    while T:
        if R<=T:
            q=T//R
            yield R,T,q
            T-=q*R
        else:
            q=(R-1)//T
            yield R,T,q
            R-=q*T


def minimum_board(z):
    """Width and height of this particular construction, not global minima."""
    if (type(z) is not Bands or not z.valid() or z.transpose
            or z.M>=z.a*z.b or z.T*(z.M-z.C)>=z.a or z.R*(z.M-z.C)>=z.b):
        raise ValueError("invalid staircase data")
    p=z.a*z.b
    N,M=z.N,z.M
    width=N-z.R*z.d
    height=M-z.T*(M-z.C)
    for i,j,q in divisions(z.R,z.T):
        m=min(i,j)
        width+=q*(m*N%p)
        height+=q*(m*M%p)
    return width,height


def verify_stair(A,B,a,b,n,z,board=None):
    W,H,a,b,_=normalized(A,B,a,b,n)
    if board is not None:
        if (type(board) not in (tuple,list) or len(board)!=2
                or any(type(i) is not int or i<=0 for i in board)
                or board[0]>W or board[1]>H):
            return False
        W,H=board
    try:
        w,h=minimum_board(z)
    except ValueError:
        return False
    return ({a,b}=={z.a,z.b} and w<=W and h<=H
            and (W-w)%(a*b)==(H-h)%(a*b)==0 and W*H-z.waste>=n*a*b)


def staircase(A,B,a,b,n):
    """Return one sufficient witness or None."""
    W,H,a,b,_=normalized(A,B,a,b,n)
    K=W*H-n*a*b
    if K<=0:
        return None
    for z in _candidates(W,H,a,b,K):
        u,v=(a,b) if z.N%a==0 else (b,a)
        candidate=Bands(u,v,z.R,z.T,z.N-z.D,z.M,z.C)
        if verify_stair(W,H,a,b,n,candidate):
            return candidate
    return None


def families(z,W,H):
    """Indexed affine runs on the normalized board."""
    w,h=minimum_board(z)
    p=z.a*z.b
    if w>W or h>H or (W-w)%p or (H-h)%p:
        raise ValueError("board outside the construction")
    A,B=(z.b,z.a),(z.a,z.b)
    left=bottom=0
    top=H
    for i,j,q in divisions(z.R,z.T):
        m=min(i,j)
        N,M=m*z.N%p,m*z.M%p
        D,C=N-m*z.d,M-m*(z.M-z.C)
        if i<=j:
            yield Family(q,B,(left,bottom,left+N,top-M),(N,0,N,-C))
            yield Family(q,A,(left,top-M,left+D,top),(N,-C,N,-C))
            yield Family(q,B,(left+D,top-C,W,top),(N,-C,0,-C))
            top-=q*C
            left+=q*N
        else:
            yield Family(q,B,(left,bottom,left+N,bottom+C),(D,M,D,M))
            yield Family(q,A,(left,bottom+C,left+D,top),(D,M,D,0))
            yield Family(q,A,(left+N,bottom,W,bottom+M),(D,M,0,M))
            bottom+=q*M
            left+=q*D
    yield Family(1,A,(left,bottom,W,top))


def _signs(W,H,m):
    yield _signed(W,H,m)
    if W%m+H%m==m:
        s,r=H%m,W%m
        yield s,r,inverse(x(s)+y(r))


class ProductPlan(Plan):
    """Cut the two signed products in synchrony. Any choice of signs is allowed."""
    transpose=False

    def __init__(self,W,H,a,b):
        if not (W>=H>0 and 2<=a<b and gcd(a,b)==1):
            raise ValueError("expected W>=H>0 and normalized 2<=a<b")
        self.W,self.H,self.a,self.b=W,H,a,b
        self.first,self.last=x(W)+y(H),y(H)+x(W)
        best=None
        for r,s,pa in _signs(W,H,a):
            for u,v,pb in _signs(W,H,b):
                if not r*s or r*s!=u*v:
                    raise ValueError("unequal or zero signed products")
                d=gcd(r,u)
                R,T=r//d,u//d
                count=sum(q for i,j,q in divisions(R,T))
                if best is None or count<best:
                    best=self.count=count
                    self.d,self.e,self.k=d,s//T,r*s
                    self.R,self.T,self.pa,self.pb=R,T,pa,pb

    def _at(self,i,j):
        a=self.pa+y(self.e*(self.T-j))
        b=self.pb+y(self.e*(self.R-i))
        def term(g,u,v):
            return g+comm(self.d*u,self.e*v)+inverse(g)
        return self._lift(term(a,i,j),term(b,j,i))+self.last,a,b

    def step(self,index,turned=False):
        if not 0<=index<self.count:
            raise IndexError(index)
        k=index
        for i,j,q in divisions(self.R,self.T):
            if k>=q:
                k-=q
                continue
            lower=i<=j
            m=min(i,j)
            if lower:
                j-=k*m
            else:
                i-=k*m
            before,g,h=self._at(i,j)
            if lower:
                j-=m
                h+=x(self.d*j)
            else:
                i-=m
                g+=x(self.d*i)
            after=self._at(i,j)[0] if j else self.last
            t=Step(before if index else self.first,after,self._lift(g,h),self.d*m,self.e*m)
            return t.reflect() if turned else t
        raise ArithmeticError("missing Euclidean index")


def product_threshold(W,H,a,b):
    """Sufficient for attaining the simultaneous positive bar bound."""
    if min(W,H)<BUDGET*a*b:
        return False
    try:
        plan=ProductPlan(max(W,H),min(W,H),a,b)
    except ValueError:
        return False
    return W*H>=plan.count*(BUDGET*a*b)**2
