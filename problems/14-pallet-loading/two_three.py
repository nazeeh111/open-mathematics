"""Pallet loading for a filling sum with two long sides and one extra band.

For normalized 3 <= a < b, bounds are within one tile when
both wall lengths are at least 3*b and the chosen height is 2*b+N*a
in [3*b,4*b). A collection of ordinary grids witnesses the lower bound.
"""
from itertools import permutations

from cyclic import Grid, normalized
from period import fitting_height
from three import _flip, _parts, floor_hull


def _score(grids):
    return sum(g.columns*g.rows for g in grids)


def _directed(W,H,a,b):
    q,r = divmod(W,b)
    N = (H-2*b)//a

    def F(j):
        return (j*b+r)//a

    hull = floor_hull(b,r,a,2*q)

    def parts(k,t):
        return tuple(x for x,n in _parts(hull,k,t) for _ in range(n))

    def first(x,z):
        # Two end columns and a middle column in the remaining space.
        y = q-x-z
        left = F(x)
        right = min(F(z),F(x+z)-left)
        start = max(x*b,left*a)
        return (
            Grid(0,0,b,a,x,N),
            Grid(start,b,b,a,y,N),
            Grid(W-z*b,2*b,b,a,z,N),
            Grid(W-F(q-x)*a,0,a,b,F(q-x),1),
            Grid(0,N*a,a,b,left,1),
            Grid(W-right*a,b,a,b,right,1),
            Grid(0,H-b,a,b,F(q-z),1),
        )

    triple = parts(3,2*q)
    if max(triple)>q:
        i,j,k = triple
        triple = (i+k-q,j,q)
    layouts = [first(q-i,q-k) for i,_,k in permutations(triple)]
    layouts.append(first(0,0))
    i,j = parts(2,q-1)
    layouts.append((
        Grid(0,0,a,b,F(i),2),
        Grid(W-(q-i)*b,0,b,a,q-i,N),
        Grid(W-a*F(j),N*a,a,b,F(j),2),
        Grid(0,2*b,b,a,q-j,N)
    ))
    # Peeling one ordinary horizontal column before the paired stacks
    # can supply the last tile if the unpeeled floor sum is odd.
    i,j = parts(2,q-2)
    end = W-b
    layouts.append((
        Grid(end,0,b,a,1,H//a),
        Grid(0,0,a,b,F(i),2),
        Grid(end-(q-1-i)*b,0,b,a,q-1-i,N),
        Grid(end-a*F(j),N*a,a,b,F(j),2),
        Grid(0,2*b,b,a,q-1-j,N)
    ))
    lower = max(layouts,key=_score)
    upper = q*N+max(sum(map(F,parts(3,2*q))), N+sum(map(F,parts(4,2*q-2))))
    return upper,tuple(z for z in lower if z.columns and z.rows)


def two_three(A,B,a,b):
    """Return bounds for the two-band case with normalized a >= 3."""
    W,H,a,b,_ = normalized(A,B,a,b,1)
    a,b = sorted((a,b))
    W,H = fitting_height(W,a,b), fitting_height(H,a,b)
    if a<=2 or min(W,H)<3*b:
        return None
    for flip,w,h in ((False,W,H),(True,H,W)):
        if h<4*b and (h-2*b)%a==0:
            bound,boxes = _directed(w,h,a,b)
            if flip:
                boxes = tuple(map(_flip,boxes))
            return bound,boxes
    return None
