"""A lattice obstruction for the area target in binary pallet loading.

Call decide(W,H,a,b,n,c=3,d=2) on positive integers. The last two
parameters choose a rational test. UNKNOWN means exactly that the
implemented bounds do not decide this input. No lattice is constructed.
"""
from fractions import Fraction as F
from math import gcd
import sys


def periods(length, a, b):
    """Number of nonnegative a,b decompositions, minus one."""
    low = (length * pow(b, -1, a)) % a
    return (length - b*low) // (a*b)


def step(size, c, d):
    r, h = divmod(c, d)
    if size <= r:
        return None
    beta = min(F(1,d), (size-r)/h)
    return beta if size/beta <= c + F(1,2) else None


def inspect(W,H,a,b,c=3,d=2):
    for x in (W,H,a,b,c,d):
        if type(x) is not int or x < 1:
            raise ValueError("Expected positive integers")
    if not (c > d >= 2 and gcd(c,d) == 1):
        raise ValueError("Choose coprime c>d>=2")
    g = gcd(a,b)
    W,H,a,b = W//g,H//g,a//g,b//g
    N,t = divmod(W*H,a*b)
    rec = dict(g=g,W=W,H=H,a=a,b=b,N=N,t=t,c=c,d=d,
               status="outside strict residue hypotheses")
    if not 1 <= t <= min(a,b)-2:
        return rec
    if W%a not in (1,a-1) or H%b not in (1,b-1):
        return rec
    eta = 1 if W%a == 1 else -1
    theta = 1 if H%b == b-1 else -1
    p,q = periods(W,a,b),periods(H,a,b)
    if min(p,q) < 0:
        return rec
    h = pow(b,-1,a)
    sign = 1 if 2*h < a else -1
    h = sign*h % a
    ell = (-sign*pow(a,-1,b)) % b
    e,f = sign*eta,sign*theta
    delta = int(e<0)+int(f<0)
    m = t*h // a
    D = max(0, m-e*(q+delta), m-f*(p+delta))
    B,C = D-m+e*(q+delta), D-m+f*(p+delta)
    u,v = F(b-ell,ell),F(a-h,h)
    W0,H0 = F(W-eta,a*ell),F(H+theta,b*h)
    rec.update(p=p,q=q,h=h,ell=ell,m=m,e=e,f=f,D=D,B=B,C=C,
               u=u,v=v,W0=W0,H0=H0,status="no forced large box")
    if D == 0:
        return rec
    if W0 < u or H0 < v:
        rec.update(status="a forced large box exceeds the anchor board",
                   excluded=True)
        return rec
    bx,by = step(u,c,d),step(v,c,d)
    if bx is None or by is None:
        rec.update(status="outside this mesh range")
        return rec
    volume = 2*c*c + min(c,2*d-1)
    cost = 6 if (c,d)==(3,2) else c*c
    demand = volume*D-cost*(B+C)
    capacity = ((W0-u)//bx+2*c+1)*((H0-v)//by+2*c+1)
    rec.update(bx=bx,by=by,volume=volume,cost=cost,demand=demand,
               capacity=capacity,excluded=(demand>capacity),
               status="lattice inequality")
    return rec


def decide(W,H,a,b,n,c=3,d=2):
    if type(n) is not int or n < 1:
        raise ValueError("Expected a positive target")
    rec = inspect(W,H,a,b,c,d)
    if n > rec["N"]:
        return "NO by normalized area"
    if n == rec["N"] and rec.get("excluded",False):
        return "NO by " + rec["status"]
    if n < rec["N"] and min(rec.get("p",0),rec.get("q",0))>=1:
        return "YES by the one-tile-short theorem"
    return "UNKNOWN"


def rational(c,d,k,mu=None):
    """Construct a physical instance. Its exact optimum can be checked
    at any finite index by applying decide to N and N-1."""
    if not all(type(v) is int for v in (c,d,k)) or not (c>d>=2 and gcd(c,d)==1 and k>=1):
        raise ValueError("Choose coprime c>d>=2 and k>=1")
    L = c+d
    bound = 2*c*c
    low = F(L*L,bound+min(c,2*d-1))
    high = F(L*L,bound)
    if mu is None:
        mu = (low+high)/2
    if not isinstance(mu,F) or not low < mu < high:
        raise ValueError("Use a Fraction strictly between the two bounds")
    h0 = pow(L,-1,d)
    a0 = (L*h0-1)//d
    j = -((-mu*k*k)//d)
    a,h = L*j+a0,d*j+h0
    b,ell = a+L,h+d
    W = a*(k*b+j+ell)+1
    H = b*(k*a+j+h)-1
    return W,H,a,b,W*H//(a*b),j,h,ell


def instance(k):
    """Return the two-fifths family, followed by the area target."""
    if type(k) is not int or k<512:
        raise ValueError("The family is stated for k >= 512")
    return rational(3,2,k,F(29,24))[:5]


def grids(k):
    """Eight blocks as (left,bottom,tile width,tile height,columns,rows)."""
    instance(k)
    return rational_grids(3,2,k,F(29,24))


def rational_grids(c,d,k,mu=None):
    W,H,a,b,N,j,h,ell = rational(c,d,k,mu)
    P = a*b
    L = a*ell
    M = b*h
    E,U = a*j,b*j
    J = E+(k-1)*P
    V,T = P-E,P-L
    data = [(0,0,M+k*P,L,b,a), (M+k*P,0,E,P+U,a,b),
            (0,L,J,H-L,a,b), (J,P+U,M+P,L+(k-1)*P,b,a),
            (J,L,M,T,b,a), (J,L+T,L,U,a,b),
            (J+M,L,V,T-1,a,b), (J+M,L+T,V,U,a,b)]
    return tuple((x,y,s,t,w//s,h//t) for x,y,w,h,s,t in data)


def tile(k,index):
    """Zero-based random access to an actual physical placement."""
    if type(index) is not int or index<0:
        raise IndexError(index)
    for x,y,s,t,n,m in grids(k):
        if index<n*m:
            row,col = divmod(index,n)
            return x+col*s,y+row*t,s,t
        index -= n*m
    raise IndexError(index)


if __name__=="__main__":
    if len(sys.argv) not in (6,8):
        raise SystemExit("usage: python3 mesh_bound.py W H a b n [c d]")
    print(decide(*(int(x,0) for x in sys.argv[1:])))
