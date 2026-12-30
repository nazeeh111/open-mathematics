"""Two families of prescribed splits with an exact guillotine answer.

For a literal vertical count, opening() and middle() return both exact
horizontal maxima and a grid certificate for each, in the original units.
Every smaller horizontal count is feasible by deletion.
"""
from typing import NamedTuple

from interleaved_layers import Run, solve, verify


class Packing(NamedTuple):
    horizontal: int
    plan: tuple[Run, ...]


class Pair(NamedTuple):
    problem: tuple[int, int, int, int]
    vertical: int
    guillotine: Packing
    unrestricted: Packing


def _ceil(x, y):
    return -(-x // y)


def _check(g, l, limit):
    if not (type(g) is int and type(l) is int and g >= 1 and 0 <= l <= limit*g):
        raise ValueError("expected a positive board index and an admissible vertical count")


def _packing(dims,l,k,plan):
    if not verify(*dims,k,l,plan):
        raise ArithmeticError("invalid packing")
    return Packing(k,tuple(plan))


def opening(g,l):
    """The opening family of the paper. Use opening(2,12) for 66 by 32."""
    _check(g,l,8)
    a,b=3*g+2,4*g+3
    dims=3*g*b,4*a,a,b
    q,t=divmod(l,8)
    k=12*g-9*q-(0,2,3,5,6,7,8,9)[t]
    grids=[]

    # Abscissas and ordinates in the equivalent 12g by 8 rectangle.
    def H(x,y,columns,rows):
        if columns and rows:
            grids.append(Run(1,x*b//4,y*a//2,b,a,columns,rows))

    def V(x,y,columns,rows):
        if columns and rows:
            grids.append(Run(1,x*b//4,y*a//2,a,b,columns,rows))

    H(0,6,3*q,1)
    V(0,0,4*q,2)
    x=12*q
    if 1<=t<=4:
        for i in range(3):
            v=max(0,min(2,t-2*i))
            V(x+4*i,0,1,v)
            H(x+4*i,3*v,1,(8-3*v)//2)
    elif t:
        V(x,0,4,1)
        for i in range(3):
            v=int(i<t-4)
            V(x+4*i,3,1,v)
            H(x+4*i,3+3*v,1,(5-3*v)//2)
    H(x+12*bool(t),0,3*(g-q-bool(t)),4)
    cuts=_packing(dims,l,k,grids)
    if q and t==4:
        ordinary=_packing(dims,l,k+1,solve(*dims,k+1,l))
    else:
        ordinary=cuts
    return Pair(dims,l,cuts,ordinary)


# For each residual count t, the triples give the numbers of verticals
# to put in three successive bands of a single width-35 block.
BANDS=(
    (0,0,0),(1,0,0),(1,1,0),(1,1,1),
    (2,2,0),(2,2,1),(2,2,2),
    (4,3,0),(4,4,0),(4,4,1),(4,4,2),(4,4,3),(4,4,4),
    (5,4,4),(5,5,4),(5,5,5),
    (7,7,2),(7,7,3),(7,7,4),(7,7,5),(7,7,6)
)


# Least number of remaining width-35 blocks for the strict gain.
THRESHOLD={4:2,5:2,6:2,7:1,8:3,11:2,14:2,15:2,16:2}


# The nontrivial blocks are given in height 16. Each row of data is
# (is_vertical,x,y,columns,rows).
BLOCKS={
    4:(
        (0,42,0,4,4),(0,0,0,6,1),(0,11,3,3,2),
        (0,0,13,5,1),(0,0,7,1,2),(1,35,12,7,1),
        (1,7,9,5,1),(1,32,4,2,2),(1,1,3,2,1),
    ),
    5:(
        (0,42,0,4,4),(0,11,0,3,2),(0,0,13,5,1),
        (0,1,10,3,1),(0,18,6,2,1),(0,1,4,1,2),
        (1,35,12,7,1),(1,32,0,2,3),(1,22,9,2,1),
        (1,8,6,2,1),(1,1,0,2,1),
    ),
    6:(
        (0,42,0,4,4),(0,11,0,3,3),(0,0,13,5,1),
        (0,0,7,1,2),(0,4,0,1,1),(1,35,12,7,1),
        (1,32,0,2,3),(1,7,9,5,1),(1,1,3,2,1),
    ),
    7:(
        (0,0,0,2,2),(0,0,6,1,2),(0,17,4,1,2),
        (0,10,10,2,2),(1,14,0,2,1),(1,24,0,2,4),
        (1,7,6,2,1),(1,0,12,2,1),
    ),
    8:(
        (0,0,10,7,2),(0,27,0,6,2),(0,84,0,3,4),
        (0,0,7,4,1),(0,49,13,3,1),(0,48,6,3,1),
        (0,6,0,3,1),(0,0,4,1,1),(1,69,0,3,3),
        (1,70,12,7,1),(1,49,9,4,1),(1,28,6,4,1),
        (1,7,3,4,1),(1,1,0,1,1),
    ),
    11:(
        (0,49,0,3,4),(0,20,0,2,3),(0,0,7,2,3),
        (0,14,13,3,1),(0,1,0,2,1),(1,34,0,3,3),
        (1,35,12,7,1),(1,14,9,4,1),(1,0,3,3,1),
        (1,15,0,1,2),
    ),
    14:(
        (0,56,0,2,4),(0,10,0,3,2),(0,0,10,3,2),
        (0,21,13,2,1),(0,17,6,2,1),(0,0,4,1,2),
        (1,31,0,5,3),(1,35,12,7,1),(1,21,9,2,1),
        (1,7,6,2,1),(1,0,0,2,1),
    ),
    15:(
        (0,56,0,2,4),(0,0,10,3,2),(0,24,0,1,3),
        (0,21,13,2,1),(0,5,0,2,1),(0,0,7,2,1),
        (0,12,3,1,1),(0,0,4,1,1),(1,31,0,5,3),
        (1,35,12,7,1),(1,21,9,2,1),(1,19,0,1,2),
        (1,14,6,1,1),(1,7,3,1,1),(1,0,0,1,1),
    ),
    16:(
        (0,42,0,4,4),(0,1,10,2,2),(0,10,0,1,2),
        (0,0,4,1,2),(1,17,0,5,3),(1,15,12,11,1),
        (1,7,6,2,1),(1,0,0,2,1),
    ),
}


def middle(g,l,grow=False):
    """5 by 7 tiles on 35g by 28, or the growing coprime version."""
    _check(g,l,28)
    a,b=(5*g+2,7*g+3) if grow else (5,7)
    dims=5*g*b,4*b,a,b
    grids=[]

    def H(x,y,columns,rows):
        if columns and rows:
            grids.append(Run(1,x*b//7,y*b//7,b,a,columns,rows))

    def V(x,y,columns,rows):
        if columns and rows:
            grids.append(Run(1,x*b//7,y*b//7,a,b,columns,rows))

    if l<=7*g:
        M=_ceil(5*l,7)
        k=25*g-M
        H(0,0,5*g-M,5)
        V(35*g-7*M,0,l,1)
        H(35*g-7*M,7,M,4)
        both=_packing(dims,l,k,grids)
        return Pair(dims,l,both,both)

    q,t=divmod(l-7*g,21)
    # q all-vertical blocks, an optional residual block, then mixed blocks.
    V(0,0,7*q,4)
    x=35*q
    rem=g-q-bool(t)
    V(x+35*bool(t),0,7*rem,1)
    H(x+35*bool(t),7,5*rem,4)
    costs=tuple(_ceil(5*v,7) for v in BANDS[t])
    M=max(costs)
    if t:
        V(x,0,7,1)
        H(x,7,5-M,4)
        for i,(v,cost) in enumerate(zip(BANDS[t],costs)):
            start=x+7*(5-M)
            V(start,7+7*i,v,1)
            H(start+5*v,7+7*i,M-cost,1)
    k=20*(g-q)-M-sum(costs)
    cuts=_packing(dims,l,k,grids)
    need=THRESHOLD.get(t)
    if need is None or g-q<need:
        return Pair(dims,l,cuts,cuts)
    grids=[]
    V(0,0,7*q,4)
    V(x+35*need,0,7*(g-q-need),1)
    H(x+35*need,7,5*(g-q-need),4)
    for vertical,u,v,c,r in BLOCKS[t]:
        w,h=(a,b) if vertical else (b,a)
        grids.append(Run(1,(x+u)*b//7,v*b//4,w,h,c,r))
    return Pair(dims,l,cuts,_packing(dims,l,k+1,grids))


def middle_profile(W,H,a,b,l):
    """The same two exact maxima on any board with the two fitting profiles."""
    if not (all(type(z) is int for z in (W,H,a,b)) and 0<a<b<=min(W,H)):
        raise ValueError("expected integer sides 0 < a < b <= min(W,H)")
    P,R=W//b,W//a
    if (P%5 or 5*R!=7*P or H//b!=4
            or [(H-i*b)//a for i in range(5)]!=[5,4,2,1,0]):
        raise NotImplementedError("outside the middle profile")
    # For each residue of x modulo 5, the first excluded width is affine.
    for x in (*range(5),*range(P-4,P+1)):
        if x*b+(R-_ceil(7*x,5)+1)*a<=W:
            raise NotImplementedError("width is not triangular")
    dims=W,H,a,b
    pair=middle(P//5,l)

    def transfer(row):
        plan=row.plan
        if any(G.times!=1 for G in plan):
            raise ArithmeticError("expected individual grids")
        lengths=[(a,b) if G.width==5 else (b,a) for G in plan]
        def compact(coords,old,new):
            pos=[0]*len(coords)
            for i in sorted(range(len(coords)),key=coords.__getitem__):
                pos[i]=max((pos[j]+new[j] for j,x in enumerate(coords)
                            if x+old[j]<=coords[i]),default=0)
            return pos
        X=compact([G.x for G in plan],[G.width*G.columns for G in plan],
                  [w*G.columns for G,(w,h) in zip(plan,lengths)])
        Y=compact([G.y for G in plan],[G.height*G.rows for G in plan],
                  [h*G.rows for G,(w,h) in zip(plan,lengths)])
        grids=[Run(1,x,y,w,h,G.columns,G.rows)
               for G,(w,h),x,y in zip(plan,lengths,X,Y)]
        return _packing(dims,l,row.horizontal,grids)

    return Pair(dims,l,transfer(pair.guillotine),transfer(pair.unrestricted))
