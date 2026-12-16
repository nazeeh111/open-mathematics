"""Optimal five-grid strips, and a seven-grid extension to taller boards.

Use on binary input in either axis order. Off-promise inputs raise ValueError. Grids and all comparisons are normalized.
"""
from cyclic import Grid, normalized
from thin import floor_sum


def _grid(out,x,y,w,h,c,r):
    if c and r:
        out.append(Grid(x,y,w,h,c,r))


def _pair_index(a,b,r,S):
    """One maximizing index in the fixed-sum pair of floors."""
    c = (b*S+2*r)%a

    def eligible(n):
        return floor_sum(n,a,b,r) - floor_sum(n,a,b,r-c-1)

    if not eligible(S+1):
        return 0
    lo,hi = 0,S
    while lo < hi:
        mid = (lo+hi)//2
        if eligible(mid+1):
            hi = mid
        else:
            lo = mid+1
    return lo


def _strip(W,H,a,b):
    """Assume b<=H<2b, H<=W. Width a tiles are called vertical."""
    L,k = H//a,(H-b)//a
    d = L-k
    Q,r = divmod(W,b)
    z = Q if b > d*a else 0
    S = max(0,z-1)
    u = _pair_index(a,b,r,S)
    one = (z*b+r)//a
    i,j = (u*b+r)//a,((S-u)*b+r)//a
    if one-d*z >= k-d+i+j-d*S:
        i,j = one,0
    out = []
    _grid(out,0,0,a,b,i,1)
    _grid(out,W-j*a,H-b,a,b,j,1)
    _grid(out,i*a,0,b,a,(W-i*a)//b,k)
    _grid(out,0,H-k*a,b,a,(W-j*a)//b,k)
    _grid(out,i*a,k*a,b,a,(W-(i+j)*a)//b,L-2*k)
    return out


def strip_grids(A,B,a,b):
    """Use at most seven grids, or raise ValueError outside the two promises."""
    W,H,a,b,_ = normalized(A,B,a,b,1)
    a,b = sorted((a,b))
    rotate = W<H
    if rotate:
        W,H = H,W
    if H<b:
        grids = []
        _grid(grids,0,0,b,a,W//b,H//a)
    elif H<2*b:
        grids = _strip(W,H,a,b)
    else:
        v = H//b
        d = (b+a-1)//a
        if H%a+v*(d*a-b) >= a:
            raise ValueError("outside the strip and affine-profile theorems")
        Q,r = divmod(W,b)
        height = (v-1)*d*a
        grids = []
        _grid(grids,0,0,b,a,Q,(v-1)*d)
        _grid(grids,Q*b,0,a,b,r//a,v-1)
        for g in _strip(W,H-height,a,b):
            grids.append(Grid(g.x,g.y+height,g.w,g.h,g.columns,g.rows))
    if rotate:
        grids = [Grid(g.y,g.x,g.h,g.w,g.rows,g.columns) for g in grids]
    return grids


def strip_maximum(A,B,a,b):
    return sum(g.columns*g.rows for g in strip_grids(A,B,a,b))
