"""Upper bounds for binary pallet loading from intersections of sampled lines.

Each pair consists of one column residue and one row residue modulo b.
The projection tests are necessary conditions. Passing them is not a
construction. All computations use hull edges and exact integer arithmetic.
"""
from fractions import Fraction

from cyclic import normalized
from period import fitting_height
from three import floor_hull


def _segments(Z, a, b):
    hull = floor_hull(-b, Z, a, Z//b)
    return [(Fraction(y-v, u-x), u-x) for (x,y),(u,v) in zip(hull,hull[1:])]


def _deficit(W, H, a, n, Q, S, edges):
    """Least possible vacancy in a Q by S sample for just the line tests.

    Return None for an infeasible request. At a fixed total long-side
    count the best sum of short-side counts is the floor of the concave
    envelope. Spend the allowed drop on the cheapest slopes first.
    """
    budget = Q*(H//a) + S*(W//a) - n
    if budget < 0:
        return None
    vacant = Q*S
    for slope, width, horizontal in edges:
        num, den = slope.numerator, slope.denominator
        length = width*(S if horizontal else Q)
        if num and length*num > budget*den:
            return max(0,vacant-budget*den//num)
        vacant -= length
        if vacant <= 0:
            return 0
        # A whole collection of copies always has integral cost.
        budget -= length*num//den
    return vacant


def _table(W, H, a, b, n):
    q,r = divmod(W,b)
    h,t = divmod(H,b)
    c,e = b-r,b-t
    edges = sorted([(m,l,False) for m,l in _segments(H,a,b)] +
                   [(m,l,True) for m,l in _segments(W,a,b)])
    costs = []
    total = 0
    for Q,S,mult in ((q,h,c*e),(q,h+1,c*t),(q+1,h,r*e),(q+1,h+1,r*t)):
        low = _deficit(W,H,a,n,Q,S,edges) if mult else 0
        if low is None:
            return None
        costs.append(low)
        total += low*mult
    if r and t:
        ll,lh,hl,hh = costs
        gap = 1+lh+hl-ll-hh
        total += max(gap,0)*min(r*t,c*e) + max(-gap,0)*min(r*e,c*t)
    return tuple(costs), total


def sample_table(A, B, side1, side2, n):
    """Return the four deficits in low-low through high-high order and waste.

    Keep the original order of the two axes. Swapping the axes swaps
    the middle two entries. Waste uses the normalized board before any
    additional compaction. The larger reduced side is the modulus.
    None means that even the per-sample line capacities exclude n.
    """
    W,H,a,b,_ = normalized(A,B,side1,side2,n)
    a,b = sorted((a,b))
    if a == b or min(W,H) < b:
        raise ValueError("requires distinct tile sides and both orientations")
    return _table(W,H,a,b,n)


def excluded(A, B, side1, side2, n):
    """True certifies a NO answer. False alone proves nothing."""
    W,H,a,b,_ = normalized(A,B,side1,side2,n)
    a,b = sorted((a,b))
    W,H = fitting_height(W,a,b),fitting_height(H,a,b)
    if a == b or min(W,H)<b:
        return n > max((W//a)*(H//b),(W//b)*(H//a))
    k = W*H-a*b*n
    if k<0:
        return True
    z = _table(W,H,a,b,n)
    return z is None or z[1]>k
