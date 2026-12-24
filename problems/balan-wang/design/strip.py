"""Surplus-three construction from paper.tex, using exact planar coordinates.

All point coordinates share a positive denominator. The optional matrix output
is only a floating point orthogonal complement. Run with --check to test every
triple using integers. This is not a critical-count phase retrieval construction.
"""
from fractions import Fraction
from itertools import combinations
import argparse
import sys


def points(depth):
    if type(depth) is not int or depth<1:
        raise ValueError('positive depth required')
    pts=[(0,0)]
    d=1
    for _ in range(depth):
        # q=1024/3840, q*lambda=1028/3840.
        left=[(1024*x,1024*x+1028*y) for x,y in pts]
        right=[(x+2816*d,y-1024*d) for x,y in left]
        pts=left+right
        d*=3840
    return [(2*x,y+d) for x,y in pts],2*d


def width_ratio(depth):
    if depth<2:
        raise ValueError('need at least three points')
    pts,d=points(depth)
    if not all(0<=x<=d and 0<=y<=d for x,y in pts):
        raise ArithmeticError('point outside square')
    low=None
    den=1
    for (a,b),(c,e),(f,g) in combinations(pts,3):
        dx,dy=c-a,e-b
        tx,ty=f-a,g-b
        det=dx*ty-dy*tx
        side=max(dx*dx+dy*dy,tx*tx+ty*ty,(dx-tx)**2+(dy-ty)**2)
        if det==0:
            raise ArithmeticError('collinear triple')
        if low is None or det*det*den<low*side:
            low,den=det*det,side
    # Square of width divided by (4/15)^(2*depth).
    ratio=Fraction(low,den*d*d)*Fraction(15,4)**(2*depth)
    if ratio<Fraction(19,7200*1200)**2:
        raise ArithmeticError('width bound failed')
    return ratio


def complement(depth):
    import numpy as np
    if depth<3:
        raise ValueError('need depth >= 3 for the frame construction')
    pts,d=points(depth)
    z=np.asarray([[1.,x/d,y/d] for x,y in pts])
    return np.linalg.qr(z,mode='complete')[0][:,3:]


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('s',type=int)
    p.add_argument('--check',action='store_true')
    p.add_argument('--complement',action='store_true')
    args=p.parse_args()
    if args.check:
        print('Squared width ratio',width_ratio(args.s),file=sys.stderr)
    if args.complement:
        import numpy as np
        np.savetxt(sys.stdout,complement(args.s),delimiter=',',fmt='%.17g')
    else:
        x,d=points(args.s)
        print('x_numerator,y_numerator,denominator')
        for i,j in x:
            print(i,j,d,sep=',')
