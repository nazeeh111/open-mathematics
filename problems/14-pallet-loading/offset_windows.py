"""A projection test at the actual area bound, regardless of the width deficit.

All public calls use the original positive integer walls, tile sides and count.
The exact-capacity corner search uses signed floor sums without a scan of strips.
"""
from dataclasses import dataclass, fields
from math import gcd

from central_hits import _minimum
from residue_windows import _positive, verify_grids
from thin import floor_sum


def _sites(E,q,L,tau,nu,sigma):
    # The horizontal break is (nu+sigma)/sigma, or 2 when nu=0.
    p,r = (nu+sigma,sigma) if sigma else (2,1)
    for t,b in ((2,1),(p,r)):
        stop = min(q,(b*E-t*tau)//(b*L))
        if stop>=0:
            yield 0,t,b
            yield stop,t,b
    bend = (r*E-p*tau)//(r*L)
    if bend>=0:
        u = max(0,min(q,bend,(E-nu*tau+L)//(2*L)))
        yield u,E-L*u,tau
    u = max(0,bend+1)
    if u<=q and 2*tau<=E-L*u:
        yield u,E-L*u,tau


def capacity(c,k,E,q,L,tau,P,nu):
    """Test the window comparison on all integral u and admissible real v."""
    sigma = (nu+k-1)//k
    for u,t,r in _sites(E,q,L,tau,nu,sigma):
        if ((c*r-k*u*t)*((P-E+L*u)*r+tau*t)
                <= k*(q-u)*P*min(nu*r,sigma*(t-r))*r):
            return False
    return True


def _interval(last, pairs):
    """All r in 0..last where each first affine function dominates its second."""
    lo,hi = 0,last
    for (s,t,d),(u,v,e) in pairs:
        A,B = s*e-u*d,t*e-v*d
        if B>0:
            lo = max(lo,-(A//B))
        elif B<0:
            hi = min(hi,A//(-B))
        elif A<0:
            return 1,0
    return lo,hi


def _solutions(lower,upper,y0,y1,P,first,last):
    """Count y=y0+y1*r mod P inside [lower(r),upper(r)] over the interval."""
    n = last-first+1
    count = n
    for (s,t,d),sign in ((upper,1),(lower,-1)):
        delta = sign*(t-d*y1)
        start = sign*(s-d*y0)+delta*first
        count += floor_sum(n,d*P,delta,start)
    return count


def corners(W,H,a,b,beta,m,n):
    """Find a canonical four-corner layout of exact capacity n, or None.

    Input is in normalized coordinates, with width first and a<b. Return
    X,Y,j giving bottom-left width bX, top-left width aY, strip width abj.
    """
    _positive(W,H,a,b,beta,m,n)
    F = (m+beta)*b-H
    alpha,rem = divmod(H-beta*b,a)
    if a>=b or not 0<F<b or alpha<=0 or rem:
        raise ValueError("incompatible height data")
    J,g = divmod(beta*b-F,a)
    g += F
    U,V = J+alpha,m+beta
    last = min((W-a-b)//(a*b),(n-U-V)//H)
    d = gcd(U,V)
    e = gcd(d,H)
    if n%e:
        return None
    period = d//e
    j0 = (n//e)*pow(H//e,-1,period)%period if period>1 else 0
    if j0>last:
        return None
    max_r = (last-j0)//period
    P = U//d
    inv = pow(V//d,-1,P) if P>1 else 0
    y0 = inv*((n-j0*H)//d)%P
    y1 = -inv*(period*H//d)%P
    lower = [(1,0,1), (b*n-U*W-j0*b*g,-period*b*g,F+g)]
    upper = [(W-a*b*j0,-period*a*b,2*a), (n-U-j0*H,-period*H,V)]
    for i in (0,1):
        for t in (0,1):
            l,h = lower[i],upper[t]
            pairs = ((l,lower[1-i]), (upper[1-t],h), (h,l))
            lo,hi = _interval(max_r,pairs)
            if lo>hi or not _solutions(l,h,y0,y1,P,lo,hi):
                continue
            while lo<hi:
                r = (lo+hi)//2
                if _solutions(l,h,y0,y1,P,lo,r):
                    hi = r
                else:
                    lo = r+1
            j = j0+period*lo
            residue = y0+y1*lo
            least = -((l[2]*residue-l[0]-l[1]*lo)//(l[2]*P))
            y = residue+least*P
            x,rem = divmod(n-V*y-j*H,U)
            core = W-a*b*j
            if rem or min(x,y)<1 or b*x+a*y>core or 2*a*y>core:
                raise ArithmeticError("corner reconstruction failed")
            return x,y,j
    return None


@dataclass(frozen=True)
class Plan:
    W: int
    H: int
    a: int
    b: int
    beta: int
    m: int
    k: int
    q: int
    L: int
    tau: int
    z: int
    E: int
    nu: int
    P: int
    flip: bool

    @property
    def upper(self):
        return self.W*self.H//(self.a*self.b)-1

    @property
    def long(self):
        return self.b>=4*self.a**3 and self.W>=800*self.a**4*self.b

    @property
    def corner(self):
        if self.upper<1:
            return None
        return corners(self.W,self.H,self.a,self.b,self.beta,self.m,self.upper)

    @property
    def exact(self):
        return self.long or self.corner is not None


def _read(W,H,a,b,flip):
    if not 2<=a<b<=min(W,H):
        return None
    D,F = -W%b,-H%b
    if not D or not F:
        return None
    beta = H*pow(b,-1,a)%a
    m = (H+F)//b-beta
    if not 1<=beta<m<=a:
        return None
    L,k = _minimum(b,a,beta)
    tau,z = _minimum(-b,a,m-1)
    q,rem = divmod(m-z,k)
    if (z<=beta or L<=k*tau or a!=z*L+k*tau or rem or q<1 or F!=q*L-tau):
        return None
    E = ((W*H-D*F)//b)%a
    if E<2*tau or b<=D+F+E:
        return None
    nu,rho = divmod(k*D,a)
    V,r = divmod(E,tau)
    U,P = (E-2*tau)//L,(a-rho)//k
    if rho<=V*L+k*r or z<k*(2*q+U) or P<=E-2*tau or z-beta<=k*(q+U):
        return None
    if not capacity(z-beta,k,E,q,L,tau,P,nu):
        return None
    return Plan(W,H,a,b,beta,m,k,q,L,tau,z,E,nu,P,flip)


def bounds(A,B,a,b):
    """Return a valid normalized upper bound on either axis, or None."""
    _positive(A,B,a,b)
    g = gcd(a,b)
    u,v = sorted((a//g,b//g))
    W,H = A//g,B//g
    plans = (_read(W,H,u,v,False),_read(H,W,u,v,True))
    return min((p for p in plans if p is not None), key=lambda p:not p.exact, default=None)


def decide(A,B,a,b,n):
    """Return True, False or None. An unmatched instance is inconclusive."""
    _positive(n)
    p = bounds(A,B,a,b)
    if p is None:
        return None
    if n>p.upper:
        return False
    return True if p.exact else None


def verify(A,B,a,b,n,p):
    """Affirmative arithmetic verifier."""
    _positive(A,B,a,b,n)
    if type(p) is not Plan or any(type(getattr(p,f.name,None)) is not f.type
                                  for f in fields(Plan)):
        return False
    return p==bounds(A,B,a,b) and n<=p.upper and p.exact


def grids(A,B,a,b):
    """Physical corner grids realizing the upper bound where the search succeeds."""
    p = bounds(A,B,a,b)
    if p is None:
        return None
    layout = p.corner
    if layout is None:
        return None
    x,y,j = layout
    u,v,W,H = p.a,p.b,p.W,p.H
    J = (H-p.m*v)//u
    alpha = (H-p.beta*v)//u
    data = [(W-(y+j*v)*u,0,u,v,y+j*v,p.beta),
            (W-(x+j*u)*v,p.beta*v,v,u,x+j*u,alpha),
            (0,H-p.m*v,u,v,y,p.m)]
    if J:
        data.insert(0,(0,0,v,u,x,J))
    if p.flip:
        data = [(t,s,h,w,r,c) for s,t,w,h,c,r in data]
    g = gcd(a,b)
    out = tuple((g*s,g*t,g*w,g*h,c,r) for s,t,w,h,c,r in data)
    if not verify_grids(A,B,a,b,p.upper,out):
        raise ArithmeticError("invalid corner projection")
    return out
