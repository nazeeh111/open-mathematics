"""Optional check of the fractional endpoint theorem on finite instances.

SciPy locates candidate primal and dual optima. All reported assertions on
these optima are verified with integer arithmetic after rational recovery.
The production solver, the manuscript and check_fixed_cover.py need no
optimizer or third-party library.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, lcm
from random import Random

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix,eye,hstack

import fixed_hole


def integers(x):
    values = [Fraction(float(z)).limit_denominator(10000) for z in x]
    den = lcm(*(z.denominator for z in values))
    return den,[z.numerator*(den//z.denominator) for z in values]


def optimize(tiles,cell_count,matrix,cost):
    # Each column is a list of cell indices, each row has target one.
    result = linprog(cost,A_eq=matrix,b_eq=np.ones(cell_count),method='highs')
    if result.status==2:
        return None
    if not result.success:
        raise ArithmeticError(result.message)
    pden,x = integers(result.x)
    dden,y = integers(result.eqlin.marginals)
    assert len(x)==len(cost)==len(tiles) and len(y)==cell_count
    cells = [0]*cell_count
    for j,col in enumerate(tiles):
        assert x[j]>=0
        assert sum(y[i] for i in col)<=cost[j]*dden
        if x[j]:
            for i in col:
                cells[i]+=x[j]
    assert all(z==pden for z in cells)
    optimum = Fraction(sum(z*m for z,m in zip(cost,x)),pden)
    assert optimum==Fraction(sum(y),dden)
    return optimum


def exceptional_side(args):
    """Recover the exceptional chamber from the digits in the theorem."""
    W,H,a,b,x,y,w,h = args
    if w==W or h==H:
        return None
    g = gcd(a,b)
    W,H,a,b,x,y,w,h = (t//g for t in args)
    p = a*b
    if w%p==0 or h%p==0:
        return None
    if w%a==0 and h%b==0:
        side = 'upper'
    elif h%a==0 and w%b==0:
        W,H,x,y,w,h = H,W,y,x,h,w
        side = 'lower'
    else:
        return None

    def axis(z,m,t,u,v):
        # Flag one forces a carry between the two margin residues.
        # The deficit requires no carry when adding the hole remainder.
        r = z-m-t
        one = lambda h:h*pow(v,-1,u)%u
        two = lambda h:h*pow(u,-1,v)%v
        return one(m)+one(r)>=u and two(m)+two(r)+t//u%v<v
    if axis(W,x,w,a,b) and axis(H,y,h,b,a):
        return side
    return None


def test(args,stats):
    W,H,a,b,x,y,w,h = args
    span = fixed_hole.spectrum(W,H,a,b,(x,y,w,h))
    cells = {(i,j):0 for i,j in product(range(W),range(H))
             if not (x<=i<x+w and y<=j<y+h)}
    if not cells:
        return
    cells.update(zip(cells,range(len(cells))))
    cols,entries,rowidx,colidx = [],[],[],[]
    for u,v,label in ((b,a,1),(a,b,0)):
        for i,j in product(range(W-u+1),range(H-v+1)):
            if i<x+w and x<i+u and j<y+h and y<j+v:
                continue
            tile = [cells[r,t] for r,t in product(range(i,i+u),range(j,j+v))]
            rowidx.extend(tile)
            colidx.extend([len(cols)]*len(tile))
            cols.append(tile)
            entries.append(label)
    m = len(cells)
    mat = csc_matrix(([1]*len(rowidx),(rowidx,colidx)),shape=(m,len(cols)))
    # Infeasibility is certified by the positive dual value of an
    # always-feasible exact covering with costly one-cell substitutes.
    if not span:
        matrix = hstack([mat,eye(m,format='csc')],format='csc')
        deficit = optimize(cols+[[i] for i in range(m)],m,matrix,[0]*len(entries)+[1]*m)
        assert deficit and deficit>0, (args,deficit)
        stats['excluded']+=1
        return
    lo = optimize(cols,m,mat,entries)
    hi = -optimize(cols,m,mat,[-c for c in entries])
    assert span.first-span.step<=lo<=span.first<=span.last<=hi<=span.last+span.step
    assert lo==span.first or hi==span.last
    stats['feasible']+=1
    stats['strict extension']+=int(lo<span.first or hi>span.last)
    stats['one step']+=int(lo==span.first-span.step or hi==span.last+span.step)
    if lo!=span.first or hi!=span.last:
        side = 'lower' if lo!=span.first else 'upper'
        assert exceptional_side(args)==side
        stats[side]+=1


def main():
    stats = Counter()
    rng = Random(921303)
    for args in ((26,27,2,3,9,8,8,9),(27,26,2,3,8,9,3,2),
                 (14,15,2,3,3,2,2,3),(14,25,2,3,5,10,4,5),
                 (12,8,2,3,2,3,3,2),(30,29,2,3,11,6,6,5)):
        test(args,stats)
    print('Selected frames',dict(stats),flush=True)
    for a,b in ((1,2),(1,3),(2,3),(2,5),(3,4),(4,6)):
        wanted = {True:14,False:14}
        candidates = []
        for _ in range(4200):
            W,H = (rng.randrange(4,17) for _ in range(2))
            x,y = rng.randrange(W),rng.randrange(H)
            w,h = rng.randrange(1,W-x+1),rng.randrange(1,H-y+1)
            if W*H==w*h or (W*H-w*h)%(a*b):
                continue
            args = W,H,a,b,x,y,w,h
            possible = bool(fixed_hole.spectrum(*args[:4],args[4:]))
            if wanted[possible] and args not in candidates:
                candidates.append(args)
                wanted[possible]-=1
            if not any(wanted.values()):
                break
        for args in candidates:
            test(args,stats)
        print('Through',a,b,dict(stats),flush=True)
    assert stats['one step']>=2 and stats['upper'] and stats['lower']


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
