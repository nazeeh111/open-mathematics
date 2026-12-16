"""Interlacing horizontal bands, with two floor-sum tests and random access.

No production routine iterates through R, T, the number of grids or the
number of tiles. Inputs to all certificate checks are the original integers.
"""
from dataclasses import dataclass

from bands import Bands
from cyclic import Grid, normalized
from thin import floor_sum


def _pair(U, p, h, lo, hi):
    """Minimum floor(Us/p)+floor(U(h-s)/p) for lo<=s<=hi."""
    base, rem = divmod(U*h,p)
    size = hi-lo+1
    # Count s with (Us mod p) <= rem.
    at_most = (floor_sum(size,p,U,U*lo)
               - floor_sum(size,p,U,U*lo-rem-1))
    return base - int(at_most<size)


def _ceiling(L,U,p,S):
    """Minimum cost of a full row or column of the crossing table."""
    q,h = divmod(S,L)
    unit = L*U//p
    result = q*unit + _pair(U,p,h,0,h)
    if h+1<L:
        result = min(result,(q-1)*unit+_pair(U,p,h+L,h+1,L-1))
    return result


def crossing_limit(z):
    """Maximum saving on the explicitly defined antidiagonal support."""
    if type(z) is not Bands or not z.valid():
        raise ValueError("invalid band parameters")
    R,T,p,N = z.R,z.T,z.a*z.b,z.N
    return min(_ceiling(R,N-z.d,p,R+T),_ceiling(T,N,p,R+T))


def verify_crossing(A,B,a,b,n,z,board=None):
    """Check the preset geometry. No waste or unique-sum hypothesis is used."""
    W,H,a,b,_ = normalized(A,B,a,b,n)
    if board is not None:
        if (type(board) not in (list,tuple) or len(board)!=2 or
                any(type(i) is not int or i<=0 for i in board)
                or board[0]>W or board[1]>H):
            return False
        W,H=board
    if type(z) is not Bands or not z.valid() or {a,b}!={z.a,z.b}:
        return False
    if z.transpose:
        W,H=H,W
    k,rem=divmod(z.base-W,a*b)
    return (not rem and z.height==H and W*H-z.waste>=n*a*b
            and k<=crossing_limit(z))


@dataclass(frozen=True)
class Crossings:
    """Width in the directed naming. Grid outputs are in original axis order.

    Crossings use 1<=i<=R and 1<=j<=T. A horizontal track includes the
    (possibly empty) segment before the first and after the last crossing.
    """
    z: Bands
    W: int

    def __post_init__(self):
        z=self.z
        limit=crossing_limit(z)
        if (type(self.W) is not int or self.W<=0 or
                (z.base-self.W)%(z.a*z.b) or self.W<z.base-limit*z.a*z.b):
            raise ValueError("width outside the construction")

    def meet(self,i,j):
        z = self.z
        r,t = z.R,z.T
        if not (1<=i<=r and 1<=j<=t):
            raise IndexError("bad crossing index")
        h = min(r+t,max(0,i*t+j*r-r*t))
        if not h:
            return 0,0
        if h==r+t:
            return self.W,self.W
        p,N = z.a*z.b,z.N
        D = N-z.d

        def cost(L,U):
            return h//L*(L*U//p) + (h%L)*U//p

        k = min(cost(r,D),cost(t,N))
        return (h*D-p*k+z.d*max(0,h-r),h*N-p*k-z.d*max(0,h-t))

    def segment(self,kind,i,j):
        z=self.z
        if kind=="A" and 1<=i<=z.R and 0<=j<=z.T:
            left = 0 if j==0 else self.meet(i,j)[1]
            right = self.W if j==z.T else self.meet(i,j+1)[0]
            y = (z.R-i)*z.M+j*z.C
            w,h,rows = z.b,z.a,z.M//z.a
        elif kind=="B" and 0<=i<=z.R and 1<=j<=z.T:
            left = 0 if i==0 else self.meet(i,j)[0]
            right = self.W if i==z.R else self.meet(i+1,j)[1]
            y = (z.R-i)*z.M+(j-1)*z.C
            w,h,rows = z.a,z.b,z.C//z.b
        else:
            raise IndexError("bad track index")
        if not (0<=left<=right<=self.W and (right-left)%w==0):
            raise ArithmeticError("invalid grid")
        if left==right:
            return None
        cols = (right-left)//w
        if z.transpose:
            return Grid(y,left,h,w,rows,cols)
        return Grid(left,y,w,h,cols,rows)


def _two_layer_exclusion(W,z):
    """Use only with the interlace waste, height and signed hypotheses."""
    a,b,r,t,d=z.a,z.b,z.R,z.T,z.d
    p=a*b
    Z=p-a*pow(a,-1,b)
    return (abs(r-t)>1 and r*d*(Z+1)<p and t*d*Z<p
            and W+r*d+(r+t)*d*Z==3*p)


def interlace(A,B,a,b,n):
    """Return a certificate, False for NO or None for unresolved.

    Only one length needs at most one filling sum. The positive waste
    must be smaller than both tile sides or equal both bar bounds.
    """
    from bands import signed_cases
    from cyclic import bar_bound, representations

    W,H,a,b,_=normalized(A,B,a,b,n)
    k=W*H-n*a*b
    flip=representations(H,a,b)>1
    if flip:
        W,H=H,W
    if (representations(H,a,b)>1 or
            not (0<k<min(a,b) or 0<k==bar_bound(W,H,a)==bar_bound(W,H,b))):
        raise ValueError("outside the one-dimension promise")
    undecided=False
    for z in signed_cases(W,H,a,b,k,flip):
        saved,rem=divmod(z.base-W,a*b)
        if rem or saved>z.ceiling or _two_layer_exclusion(W,z):
            continue
        if saved<=crossing_limit(z):
            return z
        undecided=True
    return None if undecided else False
