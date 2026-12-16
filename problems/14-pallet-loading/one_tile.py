"""Arithmetic bounds on the last candidate count for binary pallet loading.

All tests run on integer parameters. No projected cells, tiles or paired
pieces are enumerated. The finite layout compiler is separate in paired.py.
"""
from math import isqrt

from cyclic import bar_bound, footprint, normalized
from thin import floor_sum

SIDE=10**20


def last_tile(A,B,a,b,n):
    """True or False when proved, otherwise None. Work in normalized units."""
    W,H,a,b,_=normalized(A,B,a,b,n)
    a,b=sorted((a,b))
    p=a*b
    loss=W*H-n*p
    if loss<footprint(W,H,a,b):
        return False
    if a<2:
        return None
    limit=SIDE*p
    factor=1 if loss==0 else (p+loss-1)//loss
    if min(W,H)>=limit and W*H>=limit*limit*(a.bit_length()+factor):
        return True
    return None


def paired_threshold(A,B,a,b,n):
    """Short dissection for two single rectangular projections. Test all ties."""
    W,H,a,b,_=normalized(A,B,a,b,n)
    k=W*H-n*a*b
    base=10**17*a*b
    if min(W,H)<base or not 0<k==bar_bound(W,H,a)==bar_bound(W,H,b):
        return False
    for sa in (1,-1):
        r,s=sa*W%a,sa*H%a
        if r*s!=k:
            continue
        for sb in (1,-1):
            u,v=sb*W%b,sb*H%b
            if u*v!=k:
                continue
            X,Y=max(r,u),max(s,v)
            cost=(2000*X*Y+k-1)//k+100*min(X,Y).bit_length()+200
            if W*H>=base**2*cost:
                return True
    return False


def _closest(m,B,lo,hi):
    """Least distance of B*j to mZ for lo <= j <= hi, using floor sums."""
    size=hi-lo+1
    def at_most(t):
        return (floor_sum(size,m,B,B*lo)
                -floor_sum(size,m,B,B*lo-t-1))

    low,high=0,m//2
    while low<high:
        t=(low+high)//2
        if at_most(t) or at_most(m-1-t)<size:
            high=t
        else:
            low=t+1
    return low


def necessary(W,H,a,b,n,lag):
    """Check one prefix-distance inequality for a specified spacing.

    A True result is only a necessary condition. The direction of the axes
    and names of tile sides matter. Reject arguments outside the hypotheses.
    """
    W,H,a,b,_=normalized(W,H,a,b,n)
    r,s,u,v=W%a,H%a,W%b,H%b
    loss=W*H-n*a*b
    if (not 0<loss==r*s==u*v or r+s>=a or u+v>=b
            or type(lag) is not int or not r<=lag<u):
        raise ValueError("requires unique positive high products and r<=lag<u")
    A=pow(a,-1,b)
    D=_closest(a,pow(b,-1,a),lag-r+1,lag+r-1)
    T=((u-1)//lag)*v*D
    if T==0:
        return True
    # For 1<=j<=v count the integers k with T*abs(A*j-b*k)<=n*j.
    def series(c):
        return floor_sum(v,T*b,c,c)
    return v+series(T*A+n)+series(n-T*A)>0


def phase_exclusion(A,B,a,b,n):
    """Try three distances per labelling. Only a failed inequality rejects."""
    W,H,a,b,_=normalized(A,B,a,b,n)
    for w,h in ((W,H),(H,W)):
        for x,y in ((a,b),(b,a)):
            r,u=w%x,w%y
            if not 0<r<u:
                continue
            for lag in (r,min(2*r,u-1),u-1):
                try:
                    if not necessary(w,h,x,y,n,lag):
                        return True
                except ValueError:
                    break
    return False


def sharp_input(k,d):
    """The strict one-tile obstruction, including the two independent scales."""
    if type(k) is not int or type(d) is not int or k<1600 or d<1:
        raise ValueError("expected integers k>=1600, d>=1")
    a,b=4*k*d+1,4*(k+1)*d+1
    p=a*b
    base=isqrt(k)//20*p
    def length(r,s):
        return base+r+a*((s-r)*(k+1)%b)
    W,H=length(d,k*d),length(k*d,d)
    n,rem=divmod(W*H-k*d*d,p)
    if rem:
        raise ArithmeticError("invalid loss residue")
    return W,H,a,b,n
