"""An indexed physical certificate for the 43-lane theorem in two-tracks.tex.

The positive verifier uses only arithmetic. Negative decisions require
the independent next-row guard in general_lanes.thresholds.
"""
from typing import NamedTuple

from cyclic import Grid, normalized
from general_lanes import Decision, thresholds
from two_tracks import address


class Witness(NamedTuple):
    transpose: bool
    h: int
    J: int
    t: int
    p: int
    q: int

    @property
    def s(self):
        return 3*self.h+self.J

    @property
    def f(self):
        return 2*(self.s+1)-self.h

    @property
    def count(self):
        return self.t*(self.q*self.f+self.p*self.s)


def verify(A,B,u,v,n,proof):
    W,H,a,b,_ = normalized(A,B,u,v,n)
    a,b = sorted((a,b))
    if type(proof) is not Witness or len(proof)!=6:
        return False
    flip,h,J,t,p,q = proof
    if type(flip) is not bool or any(type(x) is not int or x<=0 for x in proof[1:]):
        return False
    if flip:
        W,H = H,W
    delta = p*a-q*b
    return (2*J<=h<=5*J-2 and 0<proof.s*(b-a)<a and delta>0
            and proof.f*a+proof.s*b<=H and proof.count>=n
            and t*q*b+((16*t+42)//43)*delta<=W)


def decide(A,B,u,v,n):
    """A partial decision on the requested count in either order."""
    args=A,B,u,v,n
    W,H,*_ = normalized(*args)
    for p in thresholds(*args):
        z=p.schedule
        h=2*(z.s+1)-z.f
        J=z.s-3*h
        if J<1 or not 2*J<=h<=5*J-2:
            continue
        if (H if p.transpose else W)<p.lower:
            return Decision(False,None,n-1)
        proof=Witness(p.transpose,h,J,z.t,p.p,p.q)
        if verify(*args,proof):
            return Decision(True,proof,None)
    return None


def tile(A,B,u,v,n,proof,index):
    """Locate tile index among the first n, in original physical units."""
    if not verify(A,B,u,v,n,proof):
        raise ValueError("invalid certificate")
    if type(index) is not int or not 0<=index<n:
        raise IndexError("index out of range")
    flip,h,J,t,p,q=proof
    a,b=sorted((u,v))
    lane,r=divmod(index,proof.f*q+proof.s*p)

    def packet(k):
        return address(h,J,t,lane,k)

    def preceding(k):
        # prior is the number of long packets before job k.
        return k*q+packet(k)[1]*(p-q)

    # The prefix count increases by p or q. The upper sentinel is never queried.
    lo,hi=0,proof.f+proof.s
    while hi-lo>1:
        mid=(lo+hi)//2
        if preceding(mid)<=r:
            lo=mid
        else:
            hi=mid
    tall,prior,e=packet(lo)
    w,height=(a,b) if tall else (b,a)
    x=lane*q*b+e*(p*a-q*b)+(r-preceding(lo))*w
    y=lo*a+prior*(b-a)
    return Grid(y,x,height,w,1,1) if flip else Grid(x,y,w,height,1,1)
