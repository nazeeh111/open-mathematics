"""Uniform reduction for the special height class of the two-mouth argument.

The arithmetic returns an equivalent small core. No step assumes a packing
of the core. It still needs its own proof or exact solver.
"""
from math import gcd

from cyclic import Grid, normalized, verify_grids
from period import WidthReduction, fitting_height, reduce_width


def multiplier(a):
    """Explicit polynomial from the width reduction, with generous slack."""
    if type(a) is not int or a<2:
        raise ValueError("expected the reduced short side at least two")
    E=16*a*a
    M=(4*a+6)*E
    S=1+M+4*a*(M+1)
    R=(2*a+1)*S+4*E
    U=3+4*R+4*a*(M+1)
    L=2+a*a*S+a*(M+2)
    core=S+a*(M+1)*(a*a*U*(L+2)+2)
    return core+4*E+1+(a+6)*a+(a*(4*E)**2+1)*(1+a*((4*E)**2+1))


def height_parts(H,a,b):
    """The unique nonnegative decomposition H=alpha*a+beta*b, on promise."""
    if not (2<=a<b<=H<a*b and gcd(a,b)==1):
        raise ValueError("height or sides outside the theorem")
    alpha=H*pow(a,-1,b)%b
    beta=(H-alpha*a)//b
    if beta<0 or (beta and alpha*a>=b):
        raise ValueError("no suitable height sum")
    return alpha,beta


def core_width(W,H,a,b):
    """Use the shorter of the old and uniform bounds in normalized units."""
    a,b=sorted((a,b))
    if not all(type(k) is int and k>0 for k in (W,H,a,b)):
        raise ValueError("expected four normalized positive integers")
    H=fitting_height(H,a,b)
    height_parts(H,a,b)
    p=a*b
    large=multiplier(a)*b
    old=reduce_width(W,H,a,b)
    count=max(old.removed_periods,(W-large)//p)
    return WidthReduction(W-count*p,H,p,count)


def join_core(A,B,a,b,n,grids):
    """Recompute the core and return full original-axis grids, or reject.

    Coordinates in the list are normalized. Orient the input board first if
    the theorem is to be applied along its other axis.
    """
    W,H,a,b,_=normalized(A,B,a,b,n)
    a,b=sorted((a,b))
    core=core_width(W,H,a,b)
    alpha,beta=height_parts(core.height,a,b)
    extra=core.removed_periods
    rest=n-core.tile_credit
    result=list(grids) if rest>0 else []
    if rest>0 and not verify_grids(core.width,core.height,a,b,rest,result):
        raise ValueError("insufficient core")
    if extra and alpha:
        result.append(Grid(core.width,0,b,a,extra*a,alpha))
    if extra and beta:
        result.append(Grid(core.width,alpha*a,a,b,extra*b,beta))
    if not verify_grids(W,H,a,b,n,result):
        raise ArithmeticError("expanded core certificate failed")
    return tuple(result)
