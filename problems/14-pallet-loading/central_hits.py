"""Central-residue bounds for five-input pallet loading.

The public interface takes two walls and two tile sides in either order.
decide returns True, False or None. None never excludes a packing.
The optional long_schedule method uses the earlier interval paper's
gap_schedule module. All other operations use the standard library only.
"""
from dataclasses import dataclass, fields
from math import gcd


def _floors(n, a, b, c):
    """Sum floor((b*j+c)/a) over 0<=j<n, using Euclidean divisions."""
    answer=0
    sign=1
    while True:
        q,b=divmod(b,a)
        r,c=divmod(c,a)
        answer+=sign*(q*(n*(n-1)//2)+r*n)
        if not b:
            return answer
        h=(b*(n-1)+c)//a
        if not h:
            return answer
        # Reverse the order of the level and column sums.
        answer+=sign*n*h
        sign=-sign
        n,a,b,c=h,b,a,a-c+b-1


def _minimum(b,a,n):
    """Least b*i mod a and its index over 1<=i<=n<a, with gcd(a,b)=1."""
    assert 0<n<a
    b%=a
    fixed=_floors(n,a,b,b)
    lo,hi=0,a-1
    while lo+1<hi:
        mid=(lo+hi)//2
        if fixed-_floors(n,a,b,b-mid-1):
            hi=mid
        else:
            lo=mid
    return hi,hi*pow(b,-1,a)%a


@dataclass(frozen=True)
class Plan:
    W:int
    H:int
    a:int
    b:int
    Q:int
    k:int
    z:int
    L:int
    tau:int
    q:int
    beta:int
    w:int
    s:int
    transpose:bool

    @property
    def D(self):
        return self.a+self.w*self.L+self.s

    @property
    def F(self):
        return self.q*self.L-self.tau

    @property
    def E(self):
        return self.tau*self.k*self.w+self.s-1

    @property
    def loss(self):
        """Lower bound before rounding to the required area residue."""
        return self.D*self.F+self.b*(self.E+1)

    @property
    def upper(self):
        return (self.W*self.H-self.loss)//(self.a*self.b)

    @property
    def long(self):
        return self.b>=4*self.a**3 and self.W>=800*self.a**4*self.b

    @property
    def small_witness(self):
        return (self.a==19 and self.b%19==2 and self.b>=59
                and self.Q%19==14 and self.Q>=128
                and self.W==self.Q*self.b-30 and self.H==15*self.b-7)

    @property
    def exact(self):
        return self.long or self.small_witness


def _recognize(W,H,a,b,flip):
    if not 2<=a<b<=min(W,H):
        return None
    beta=H*pow(b,-1,a)%a
    F=(-H)%b
    D=(-W)%b
    m=(H+F)//b-beta
    if not (1<=beta<m<=a and D>a and F and D+F<b):
        return None
    L,k=_minimum(b,a,beta)
    tau,z=_minimum(-b,a,m-1)
    q,rem=divmod(m-z,k)
    if rem or not (q>=1 and z>beta and L>k*tau and F==q*L-tau and a==z*L+k*tau):
        return None
    w,s=divmod(D-a,L)
    if not (w>=1 and k*w>=2 and 1<=s<=tau):
        return None
    plan=Plan(W,H,a,b,(W+D)//b,k,z,L,tau,q,beta,w,s,flip)
    E=plan.E
    M=a-k*(D-a)
    P=M//k
    if P<1 or b<=D+F+E:
        return None
    c=z-beta
    U=(E-2*tau)//L
    if z<k*(2*q+U):
        return None
    vertex=min(q,(E-tau)//(2*L))
    T=max(j*(E-tau-L*j) for j in (vertex,min(vertex+1,q)))
    surplus=c*P-k*q*M
    if not (surplus>(E-2*tau)*c and tau*surplus>k*T*P):
        return None
    return plan


def _require(*numbers):
    if not all(type(v) is int and v>0 for v in numbers):
        raise ValueError("positive integers required")


def bounds(A,B,x,y):
    """Return a plan on the normalized model, or None outside the theorem."""
    _require(A,B,x,y)
    g=gcd(x,y)
    a,b=sorted((x//g,y//g))
    U,V=A//g,B//g
    return _recognize(U,V,a,b,False) or _recognize(V,U,a,b,True)


def decide(A,B,x,y,n):
    """Apply the exclusion at all matched widths and either exact rule."""
    _require(n)
    p=bounds(A,B,x,y)
    if p is None:
        return None
    if n>p.upper:
        return False
    return True if p.exact else None


def verify(A,B,x,y,n,p):
    """Verify an affirmative arithmetic certificate against the five inputs."""
    _require(A,B,x,y,n)
    if type(p) is not Plan or any(type(getattr(p,f.name,None)) is not f.type for f in fields(p)):
        return False
    return p==bounds(A,B,x,y) and p.exact and p.upper>=n


def long_schedule(A,B,x,y):
    """The earlier indexed construction, when the two size bounds hold."""
    from gap_schedule import GapSchedule
    p=bounds(A,B,x,y)
    if p is None or not p.long:
        raise ValueError("outside the long-board class")
    schedule=GapSchedule(A,B,x,y)
    if schedule.count!=p.upper:
        raise ArithmeticError("mismatched interval certificate")
    return schedule


def grids26(A,B,x,y):
    """Return 26 normalized grids for the d>=3 and Q=14 mod 19 subfamily.

    The fields are left, bottom, tile width, tile height, columns, rows.
    Multiply all four geometric fields by gcd(x,y) for physical lengths.
    """
    p=bounds(A,B,x,y)
    if p is None or not p.small_witness:
        raise ValueError("outside the 26-grid class")
    b,W,H=p.b,p.W,p.H
    R=2*b+15
    X=[(14+15*j)*b for j in range(8)]
    out=[]
    def box(l,bottom,r,top,w,h):
        cols,r1=divmod(r-l,w)
        rows,r2=divmod(top-bottom,h)
        if r1 or r2 or cols<1 or rows<1:
            raise ArithmeticError("nonintegral rectangle")
        if p.transpose:
            out.append((bottom,l,h,w,rows,cols))
        else:
            out.append((l,bottom,w,h,cols,rows))

    box(0,0,15*b-30,2*b,19,b)
    box(0,2*b,X[0],2*b+R,b,19)
    box(15*b-30,0,W,R,b,19)
    below=0
    for j,size in enumerate((2,2,2,2,1,1,1),1):
        Y=R+2*b+below
        Z=Y-size*b
        rise=size*(b-2)
        box(0,Y,X[j],Y+rise,b,19)
        box(X[j]-30,Z,W,Z+rise,b,19)
        box(X[j-1],Z,X[j]-30,Y,19,b)
        below+=rise
    box(X[4],R+8*(b-2),W-2,R+8*(b-2)+b,19,b)
    box(X[7],H-b,W-7,H,19,b)
    if len(out)!=26 or sum(c*r for _,_,_,_,c,r in out)!=p.upper:
        raise ArithmeticError("unexpected grid count")
    return tuple(out)


if __name__=='__main__':
    from argparse import ArgumentParser
    from dataclasses import asdict
    from json import dumps
    parser=ArgumentParser(description=__doc__)
    for name in ('A','B','a','b','n'):
        parser.add_argument(name,type=int)
    args=parser.parse_args()
    p=bounds(args.A,args.B,args.a,args.b)
    result=decide(args.A,args.B,args.a,args.b,args.n)
    print(dumps({'result':{True:'YES',False:'NO',None:'UNKNOWN'}[result],
                 'upper':p.upper if p else None,
                 'optimum':p.upper if p and p.exact else None,
                 'plan':asdict(p) if p else None}))
