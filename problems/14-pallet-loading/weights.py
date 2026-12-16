"""Two periodic cell weights bound each orientation separately.

Use only after checking that both positive bar minima equal the requested
waste. All possible high/low choices are retained in a tie. Fractions are
exact. The code never constructs the interpolation or lists its breakpoints.
"""
from fractions import Fraction

from cyclic import bar_bound, normalized


def slopes(m,c,h):
    """Return the two denominator-bounded ratios and two endpoint ratios."""
    if not 0<h<m:
        raise ValueError("expected an interval strictly shorter than the modulus")
    J=pow(c,-1,m)
    # Neighbors of J/m among fractions with denominators at most h.
    # The determinant stays one in absolute value. The two final
    # denominators sum to more than h, excluding any fraction between.
    p0,q0,p1,q1=0,1,1,0
    num,den=J,m
    while True:
        q,r=divmod(num,den)
        if q0+q*q1>h:
            break
        p0,p1=p1,p0+q*p1
        q0,q1=q1,q0+q*q1
        num,den=den,r
    t=(h-q0)//q1
    low,high=sorted((Fraction(p0+t*p1,q0+t*q1),Fraction(p1,q1)))
    return ((J-m*low,m*high-J),
            (Fraction(h*J%m,h),Fraction(-h*J%m,h)))


def _ceiling(q):
    return (q.numerator+q.denominator-1)//q.denominator


def minimum_count(a,b,r,v,signed,k):
    """Minimum number forced of width-b tiles, for this signed assignment."""
    Bx,Ex=slopes(a,b,r)
    By,Ey=slopes(b,a,v)
    z=signed*r*v-k
    def bound(x,y):
        if z>=0:
            return z*min(x[0]*y[0],x[1]*y[1])
        return -z*min(x[0]*y[1],x[1]*y[0])
    return _ceiling(max(bound(Bx,Ey),bound(Ex,By)))


def orientation_bounds(A,B,a,b,n):
    """Possible lower bounds (width b, width a), with sign labels.

    Absence of a pair fitting the budget n rejects. Presence of a pair is
    not sufficient. A and B are the original wall dimensions.
    """
    W,H,a,b,_=normalized(A,B,a,b,n)
    k=W*H-n*a*b
    if not 0<k==bar_bound(W,H,a)==bar_bound(W,H,b):
        raise ValueError("positive tight waste needed at both moduli")
    pairs={}
    for sa in (1,-1):
        r,s=sa*W%a,sa*H%a
        if r*s!=k:
            continue
        for sb in (1,-1):
            u,v=sb*W%b,sb*H%b
            if u*v!=k:
                continue
            pairs[sa,sb]=(minimum_count(a,b,r,v,sa*sb,k),
                          minimum_count(b,a,u,s,sa*sb,k))
    if not pairs:
        raise ArithmeticError("no minimizing residues")
    return pairs


def weight_exclusion(A,B,a,b,n):
    """True proves that the proposed packing is impossible."""
    try:
        pairs=orientation_bounds(A,B,a,b,n)
    except ValueError:
        return False
    return all(x+y>n for x,y in pairs.values())
