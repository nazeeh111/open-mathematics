"""Certify horizontal propagation in the three-colour groups of cores.md.

Integer endpoints use units w/N on the horizontal axis. Every stored
assertion is about an OPEN interval at the height and on a small band.
No floating point, external libraries, or assertion stripping.
"""
from math import isqrt
import json


N=100000000
M=48
WLO,WHI=923,924
H=48500000


def bound(n):
    # n/(2*M) is the signed vertical component of an exact unit step.
    a=((2*M)**2-n*n)*(1000*N)**2
    low=isqrt(a//(2*M*WHI)**2)
    high=isqrt(a//(2*M*WLO)**2)+1 if a else 0
    return low,high


def rules(j):
    for n in range(-2*M,2*M+1):
        p,q=bound(n)
        for col in range(-2,3):
            # y = (j+1/2)/(2M) + n/(2M); subtract the column's origin.
            i,side=divmod(col,2)
            row,local=divmod(j+n-3*M*i//2+M*side//2,M)
            colour=3*side+row%3
            if colour in (1,2):
                continue
            index=min(local,M-1-local)
            base=2*N*(i+side)
            # Positions at the target equal source positions plus shift.
            for a,b in ((p,q),(-q,-p)):
                yield colour,index,side,base+b,base+a


def certify():
    if not (M>0 and M%2==0 and 0<H<N//2 and 0<WLO<=WHI):
        raise ValueError("invalid data")
    bands=[(H,N-H) for _ in range(M//2)]
    library=[list(rules(j)) for j in range(M//2)]
    changed=0
    for epoch in range(1,121):
        old=bands[:]
        for j,commands in enumerate(library):
            x,y=bands[j]
            left=[x]*3
            right=[y]*3
            for colour,index,side,b0,b1 in commands:
                a,b=bands[index]
                if side:
                    a,b=-b,-a
                l,r=b0+a,b1+b
                if max(x,l)>=min(y,r):
                    continue
                if colour==0:
                    return dict(levels=M,scaled_width=[WLO,WHI,1000],
                                scale=N,seed=[H,N-H],sweep=epoch,
                                extensions=changed,level=j,
                                overlap=[max(x,l),min(y,r)])
                left[colour-3]=min(left[colour-3],l)
                right[colour-3]=max(right[colour-3],r)
            u=max(-N//2,max(left))
            v=min(3*N//2,min(right))
            if u<x or v>y:
                bands[j]=(u,v)
                changed+=1
        if bands==old:
            break
    raise ArithmeticError("no contradiction")


if __name__=="__main__":
    print(json.dumps(certify(),indent=2))
