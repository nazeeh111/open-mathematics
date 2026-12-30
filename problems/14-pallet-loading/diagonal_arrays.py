"""A five-integer reader for the complementary family in diagonal-arrays.tex."""
from math import gcd
from diagonal_reader import Optimum


class Pallet:
    """Normalize first. Raise ValueError outside the theorem's domain."""
    def __init__(self,A,B,a,b):
        if any(type(v)!=int or v<=0 for v in (A,B,a,b)):
            raise ValueError('Lengths must be positive integers.')
        self.scale=g=gcd(a,b)
        a,b=sorted((a//g,b//g))
        if a<3 or a%2==0 or b!=a+2:
            raise ValueError('The reduced tile lengths must be odd and differ by two.')
        P=a*b
        for transposed,W,H in [(False,A//g,B//g),(True,B//g,A//g)]:
            t=H%a
            if not (1<=t<=a-2 and W%a==1 and (W+t)%b==0 and (H+1)%b==0):
                continue
            p,dx=divmod(2*W-b-a*t-P*(1+t%2),2*P)
            q,dy=divmod(2*H-a-b*t-P*(1+t%2),2*P)
            if dx or dy or min(p,q)<0:
                continue
            self.transposed=transposed
            self.normalized=(W,H,a,b,t,p,q)
            self.layout=Optimum(a,t,p,q)
            assert (self.layout.W,self.layout.H)==(W,H)
            self.capacity=self.layout.n
            return
        raise ValueError('No ordering meets the residue and filling-sum conditions.')

    def fits(self,n):
        if type(n)!=int or n<=0:
            raise ValueError('The requested count must be a positive integer.')
        return n<=self.capacity

    def tile(self,k):
        if type(k)!=int or not 0<=k<self.capacity:
            raise IndexError(k)
        x,y,w,h=self.layout.tile(k)
        if self.transposed:
            x,y,w,h=y,x,h,w
        return tuple(value*self.scale for value in (x,y,w,h))


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('A','B','a','b','n'):
        parser.add_argument(key,type=int)
    parser.add_argument('--index',type=int,help='Zero-based tile in the requested packing')
    ns=parser.parse_args()
    try:
        reader=Pallet(ns.A,ns.B,ns.a,ns.b)
        fits=reader.fits(ns.n)
    except ValueError as e:
        parser.error(str(e))
    print('capacity',reader.capacity,'fits',fits)
    if ns.index is not None:
        if not fits or not 0<=ns.index<ns.n:
            parser.error('Tile index requires a feasible count and an index in its range.')
        print('x y width height',*reader.tile(ns.index))
