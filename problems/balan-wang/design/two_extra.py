"""Rational bounds on the unrestricted optimum with n-2 columns (positive.tex).

Isolate y=sin(pi/(2n))^2 via the largest zero of U_{n-1}(1-2y).
Use strict rational endpoints and the increasing squared score on 0 < y < 1/2.
Only Python integers are used.
"""
import argparse
from math import isqrt


def chebyshev(n,x,d):
    """d^(n-1) U_{n-1}(x/d)."""
    a,b=1,2*x
    dd=d*d
    for _ in range(2,n):
        a,b=b,2*x*b-dd*a
    return b


def bracket(n,digits=14):
    if type(n) is not int or n<4 or type(digits) is not int or digits<1:
        raise ValueError('n >= 4 and positive digit count required')
    scale=10**digits
    def floor_score(num,den):
        # y=num/den and lambda=2*n*y^2/(2*(n-2)*y^2+(1-2*y)^2)
        top=2*n*num*num*scale*scale
        bottom=2*(n-2)*num*num+(den-2*num)**2
        return isqrt(top//bottom)
    # sin(pi/(2n))^2 < 3/n^2 < sin(pi/n)^2 by the chord inequality.
    lo,hi,den=0,3,n*n
    while True:
        lo*=2
        hi*=2
        den*=2
        mid=(lo+hi)//2
        side=chebyshev(n,den-2*mid,den)
        if side>0:
            lo=mid
        elif side<0:
            hi=mid
        else:
            # Keep both endpoints strict, even in case of an exact rational root.
            value=floor_score(mid,den)
            return value-1,value+1,scale
        a,b=floor_score(lo,den),floor_score(hi,den)
        if a==b:
            return a,b+1,scale
        if b==a+1 and den>n*n*scale*scale*16:
            return a,b+1,scale


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int,nargs='+')
    p.add_argument('--digits',type=int,default=14)
    args=p.parse_args()
    for n in args.n:
        a,b,s=bracket(n,args.digits)
        print(f'n={n}, m={n-2}: {a}/{s} < optimal tau < {b}/{s}')
