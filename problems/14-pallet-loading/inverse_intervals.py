"""Pallet loading on both sides of the inverse midpoint.

Board and transport need only the standard library. For indexed constructions,
place signed_strip.py, half_reader.py, diagonal_reader.py, diagonal_template.py
and below_area.py from the companion papers on the Python search path.
Coordinates and ranks are integers. The public Pallet interface uses original
units. An answer of None means the tests leave a gap.
"""
from dataclasses import dataclass,replace
from functools import lru_cache
from math import gcd
from bisect import bisect_left,insort


def _need(ok,msg):
    if not ok:raise ValueError(msg)


@dataclass(frozen=True)
class Board:
    a:int
    b:int
    t:int
    p:int
    q:int
    sigma:int=1
    tau:int=1

    def __post_init__(self):
        a,b,t=self.a,self.b,self.t
        _need(all(type(z) is int for z in (a,b,t,self.p,self.q,self.sigma,self.tau)),
              'integer parameters required')
        _need(gcd(a,b)==1 and 1<=t<min(a,b)-1 and min(self.p,self.q)>=0,
              'reduced sides, positive small waste and filling sums required')
        _need(abs(self.sigma)==abs(self.tau)==1,'signs must be 1 or -1')
        _need(0<t*abs(self.E)<a and 0<t*abs(self.D)<b,'outside both inverse intervals')

    @property
    def U(self):return pow(self.b,-1,self.a)
    @property
    def Z(self):return (self.b*self.U-1)//self.a
    @property
    def E(self):return 2*self.U-self.a
    @property
    def D(self):return 2*self.Z-self.b
    @property
    def P(self):return self.a*self.b
    @property
    def W(self):
        a,b=self.a,self.b
        return self.p*self.P+b*(self.sigma*self.U%a)+a*(self.tau*self.t*self.Z%b)
    @property
    def H(self):
        a,b=self.a,self.b
        return self.q*self.P+a*(self.tau*self.Z%b)+b*(self.sigma*self.t*self.U%a)
    @property
    def n(self):return self.W*self.H//self.P
    @property
    def sign(self):return 1 if self.E>0 else -1
    def transpose(self):
        return Board(self.b,self.a,self.t,self.q,self.p,-self.tau,-self.sigma)
    def formal(self):
        m=self.t+3-self.t%2
        return replace(self,a=m+(self.E<0)*2,b=m+(self.E>0)*2)

    @classmethod
    def from_walls(cls,W,H,a,b):
        _need(all(type(x) is int and x>0 for x in (W,H,a,b)) and min(a,b)>2,
              'positive integer walls and sides above two required')
        t=W*H%(a*b)
        s=1 if W%a==1 else -1
        r=1 if (-H)%b==1 else -1
        small=cls(a,b,t,0,0,s,r)
        p,x=divmod(W-small.W,a*b)
        q,y=divmod(H-small.H,a*b)
        _need(x==y==0 and min(p,q)>=0,'outside the signed family or no filling sums')
        return replace(small,p=p,q=q)


@dataclass(frozen=True)
class Grid:
    x:int
    y:int
    u:int
    z:int
    w:int
    h:int
    @property
    def count(self):
        return (self.u-self.x)//self.w*((self.z-self.y)//self.h)
    def tile(self,i):
        if type(i) is not int or not 0<=i<self.count:raise IndexError(i)
        r,c=divmod(i,(self.u-self.x)//self.w)
        return self.x+c*self.w,self.y+r*self.h,self.w,self.h


def verify(B,G):
    """Check an explicit list of rectangular grids covering the area floor."""
    n=0
    events=[]
    for g in G:
        _need(isinstance(g,Grid) and all(type(v) is int for v in
              (g.x,g.y,g.u,g.z,g.w,g.h)),'integer Grid required')
        _need((g.w,g.h) in ((B.a,B.b),(B.b,B.a)) and
              0<=g.x<g.u<=B.W and 0<=g.y<g.z<=B.H and
              (g.u-g.x)%g.w==(g.z-g.y)%g.h==0,'invalid grid')
        events.extend([(g.x,1,g.y,g.z),(g.u,-1,g.y,g.z)])
        n+=g.count
    active=[]
    for x,flag,y,z in sorted(events):
        if flag<0:active.remove((y,z))
        else:
            i=bisect_left(active,(y,z))
            _need((not i or active[i-1][1]<=y) and (i==len(active) or z<=active[i][0]),
                  'overlapping grids')
            insort(active,(y,z))
    _need(n==B.n,'wrong number of tiles')
    return True


def _floors(n,m,u,v):
    total=0
    while n:
        q,u=divmod(u,m)
        total+=q*n*(n-1)//2
        q,v=divmod(v,m)
        total+=q*n
        n,v=divmod(u*n+v,m)
        m,u=u,m
    return total


@lru_cache(maxsize=512)
def _skip(m,u,v,span):
    # First k >= 0 with (v+uk) mod m in [0,span].
    if v<=span:return 0
    lo,hi=0,m
    while lo+1<hi:
        n=(lo+hi)//2
        if _floors(n,m,u,v)>_floors(n,m,u,v-span-1):hi=n
        else:lo=n
    return lo


class Change:
    """Map individual retained or unretained grid endpoints."""
    def __init__(self,B,T):
        _need(replace(B,a=T.a,b=T.b)==T and B.sign==T.sign,
              'different counts, residue signs, waste or inverse interval')
        self.B,self.T=B,T
        self.data=[(x.a,x.b,x.P,x.E,x.D) for x in (B,T)]

    def point(self,z,y=False):
        a,b,P,E,D=self.data[0]
        A,B,Q,F,G=self.data[1]
        s,r=self.B.sigma,self.B.tau
        xspan,yspan=(self.B.t,1) if y else (1,self.B.t)
        # Independent predecessor distances in the two cyclic orders.
        ja=_skip(b,r*a,(-r*z)%b,yspan)
        ib=_skip(a,-s*b,(s*z)%a,xspan)
        z-=ja*a+ib*b
        I=s*((s*z)%a)
        J=r*((-r*z)%b)
        f,w=divmod(2*z-b*E*I-a*D*J,P)
        v,h=divmod(Q*f+B*F*I+A*G*J,2)
        if w or h or abs(I)>xspan or abs(J)>yspan:raise ArithmeticError('labels')
        return v

    def grid(self,g):
        x,u=self.point(g.x),self.point(g.u)
        y,z=self.point(g.y,True),self.point(g.z,True)
        if x==u or y==z:return None
        w,h=(self.T.a,self.T.b) if g.w==self.B.a else (self.T.b,self.T.a)
        if not (x<u and y<z and (u-x)%w==(z-y)%h==0):
            raise ArithmeticError('nonpositive or fractional grid')
        return Grid(x,y,u,z,w,h)


def transport(B,T,grids):
    """Change both tile sides. No loop on the number of vacancies or tiles."""
    G=tuple(grids)
    verify(B,G)
    f=Change(B,T)
    H=tuple(new for g in G if (new:=f.grid(g)) is not None)
    verify(T,H)
    return H


def _limit(p,q,e):
    return 2*p*q+((p%2)*(q%2) if e else 2-p-q-(p+q)%2)


def strip_case(p,q,t):
    """Input ordered with sigma=sign(E), tau=-sigma."""
    if min(p,q)==0:return False
    r,e=divmod(t,2)
    if t==1 or (not e and q>=r+(r%2==0)):return 'strip'
    if p==1:return False
    bound=4*q-1 if e else max(2,6*q-4-2*(q%2))
    if t<=bound or p>=(r+1 if e else t-1):return 'strip'
    if p==2 or q==1 or t>(2*p-1-e)*(2*q-1+e)+1:return False
    if r<=_limit(p-1,q-1,e):return 'frame'
    return None


def ceiling(p,q,e):
    """Below-half complementary branch. Maximum permitted by upper tests."""
    if min(p,q)==0:return 2-e
    X,Y=2*p+3-e,2*q+3-e
    z=2*_limit(p+1-e,q+1-e,e)+e
    for size,slope,constant in ((8,22,188),(10,24,252),(12,25,290)):
        if min(X,Y)>=size:
            z=min(z,(5*X*Y-slope*(X+Y)+constant)//5-1)
    return z-(z-e)%2


def _kind(B):
    p,q,t=B.p,B.q,B.t
    r,e=divmod(t,2)
    if B.sigma!=B.tau:
        if B.sigma!=B.sign:return 'transpose'
        return strip_case(p,q,t)
    if B.sigma<0:return 'transpose'
    if B.sign>0:
        return 'diagonal' if t==1 or (min(p,q)>0 and r<=_limit(p,q,e)) else False
    if t>ceiling(p,q,e):return False
    if min(p,q)>=(t-1)//2:return 'square'
    if min(p,q)>=2:
        if strip_case(q-1,p-1,t):return 'frame'
        if strip_case(p-1,q-1,t):return 'other frame'
        if not e and (strip_case(p-1,q-1,t-1) or strip_case(q-1,p-1,t-1)):
            return 'last cell'
    return None


def attained(B):
    k=_kind(B)
    if k=='transpose':return attained(B.transpose())
    return k if k in (False,None) else True


def _at(grids,i):
    for g in grids:
        if i<g.count:return g.tile(i)
        i-=g.count
    raise IndexError(i)


class _Bands:
    """Transport bounded grids per band and sum quadratic tile counts."""
    def __init__(self,B):
        from signed_strip import Reader
        F=B.formal()
        if B.sign>0:self.source=Reader(F.a,F.t,F.p,F.q)
        else:self.source=Reader(F.b,F.t,F.q,F.p,True)
        self.change=Change(F,B)
        self.extra=self.move(self.source.extra)
        self.n=B.n
        self.groups=[]
        total=0
        for j,n,*_ in self.source.groups:
            # Remove both endpoints of a progression before interpolation.
            seq=[(j,1)]
            if n>2:seq.append((j+4,n-2))
            if n>1:seq.append((j+4*(n-1),1))
            for h,m in seq:
                y=[sum(g.count for g in self.line(h+4*i))
                   for i in range(min(3,m))]
                c=y[0]
                d=y[1]-c if m>1 else 0
                a=y[2]-2*y[1]+c if m>2 else 0
                coeff=(c,d,a)
                w=self.sum(m,coeff)
                if w:
                    self.groups.append((h,m,total,coeff))
                    total+=w
        self.core=total
        if self.core+sum(g.count for g in self.extra)!=self.n:
            raise ArithmeticError('transported group totals')

    @staticmethod
    def sum(k,coeff):
        c,d,a=coeff
        return k*c+d*k*(k-1)//2+a*k*(k-1)*(k-2)//6

    def move(self,grids):
        return [z for g in grids if (z:=self.change.grid(g)) is not None]

    @lru_cache(maxsize=8)
    def line(self,j):
        return self.move(self.source.grids(j))

    def tile(self,i):
        if type(i) is not int or not 0<=i<self.n:raise IndexError(i)
        if i>=self.core:return _at(self.extra,i-self.core)
        h,m,total,cf=next(g for g in reversed(self.groups) if g[2]<=i)
        lo,hi=0,m
        while lo+1<hi:
            a=(lo+hi)//2
            if total+self.sum(a,cf)<=i:lo=a
            else:hi=a
        return _at(self.line(h+4*lo),i-total-self.sum(lo,cf))


class _Square:
    """Below-half complementary construction with diagonal grids."""
    def __init__(self,B):
        self.C=B.a*B.Z
        self.N=B.b*B.U
        self.m=B.t+1
        self.area=B.U*B.Z
        self.core=self.m**2*self.area
        self.B=B
        self.n=B.n
        C,N=self.C,self.N
        W0,H0=self.m*C+1,self.m*N-1
        self.extra=[]
        if W0<B.W:
            self.extra.extend([Grid(W0,0,B.W,C,B.b,B.a),
                               Grid(W0,C,B.W,H0,B.a,B.b)])
        if H0<B.H:
            self.extra.extend([Grid(0,H0,N,B.H,B.b,B.a),
                               Grid(N,H0,B.W,B.H,B.a,B.b)])
        if self.core+sum(g.count for g in self.extra)!=self.n:
            raise ArithmeticError('diagonal count')

    def tile(self,i):
        if type(i) is not int or not 0<=i<self.n:raise IndexError(i)
        if i>=self.core:return _at(self.extra,i-self.core)
        q,s=divmod(i,self.area)
        j,x=divmod(q,self.m)
        B=self.B
        if x==j:
            row,col=divmod(s,B.U)
            return x*self.C+col*B.b,j*self.N+row*B.a,B.b,B.a
        row,col=divmod(s,B.Z)
        return (x*self.C+(x>j)+col*B.a,j*self.N-(x<j)+row*B.b,B.a,B.b)


class _Wrap:
    def __init__(self,child,outer=(),offset=(0,0),transpose=False):
        self.child,self.outer,self.offset,self.transpose=child,outer,offset,transpose
        self.n=child.n+sum(g.count for g in outer)

    def tile(self,i):
        if type(i) is not int or not 0<=i<self.n:raise IndexError(i)
        if i>=self.child.n:
            return _at(self.outer,i-self.child.n)
        x,y,w,h=self.child.tile(i)
        if self.transpose:x,y,w,h=y,x,h,w
        return self.offset[0]+x,self.offset[1]+y,w,h


def _frame(B):
    # Toggle tau and remove one complete period in each direction.
    W,H,a,b=B.W,B.H,B.a,B.b
    M=a*(B.tau*B.t*B.Z%b)
    C=a*(B.tau*B.Z%b)
    inner=replace(B,tau=-B.tau,p=B.p-1,q=B.q-1)
    if (inner.W,inner.H)!=(W-2*M,H-2*C):raise ArithmeticError('frame')
    boxes=(Grid(0,0,W-M,C,b,a),Grid(M,H-C,W,H,b,a),
           Grid(0,C,M,H,a,b),Grid(W-M,0,W,H-C,a,b))
    return _Wrap(witness(inner),boxes,(M,C))


def witness(B):
    """A compact indexed layout at the area bound when attained(B) is True."""
    kind=_kind(B)
    if kind=='transpose':
        plan=_Wrap(witness(B.transpose()),transpose=True)
    elif kind=='diagonal':
        from half_reader import Lift
        plan=Lift(B.a,B.b,B.t,B.p,B.q)
    elif kind=='strip':
        plan=_Bands(B)
    elif kind=='square':
        plan=_Square(B)
    elif kind=='frame':
        plan=_frame(B)
    elif kind=='other frame':
        plan=_Wrap(_frame(B.transpose()),transpose=True)
    elif kind=='last cell':
        inner=replace(B,t=B.t-1)
        W,H,a,b=inner.W,inner.H,B.a,B.b
        plan=_Wrap(witness(inner),(Grid(W,0,B.W,H+1,a,b),
               Grid(0,H,W-1,B.H,a,b),Grid(W-1,H+1,B.W,B.H,b,a)))
    else:
        raise ValueError('no area-bound construction here')
    if plan.n!=B.n:raise ArithmeticError('packing count')
    return plan


class Pallet:
    """Original dimensions in arbitrary order, with a three-valued decision."""
    def __init__(self,W,H,a,b):
        _need(all(type(x) is int and x>0 for x in (W,H,a,b)),'positive lengths required')
        self.scale=g=gcd(a,b)
        W,H,a,b=W//g,H//g,a//g,b//g
        for d,s in ((a,b),(b,a)):
            try:
                B=Board.from_walls(W,H,d,s)
                break
            except ValueError:continue
        else:raise ValueError('no supported ordered residue pair and filling sums')
        self.board=B
        self.area=B.n
        self.attained=attained(B)
        self.layout=None
        if self.attained:
            self.lower=self.area
        elif min(B.p,B.q)>=1 or B.sigma==B.tau==B.sign:
            self.lower=self.area-1
        else:self.lower=0
        self.upper=self.area-int(self.attained is False)

    def fits(self,n):
        _need(type(n) is int and n>0,'positive integer request required')
        if n>self.upper:return False
        if n<=self.lower:return True
        return None

    def tile(self,i):
        if type(i) is not int or not 0<=i<self.lower:raise IndexError(i)
        B=self.board
        if self.layout is None:
            if self.attained:self.layout=witness(B)
            elif min(B.p,B.q)>=1:
                import below_area
                args=B.W,B.H,B.a,B.b
                self.layout=below_area.Reader(*args,below_area.certificate(*args))
                if self.layout.count!=self.lower:raise ArithmeticError('one-below count')
            else:
                from half_reader import Optimum
                T=B if B.sign>0 else B.transpose()
                self.layout=_Wrap(Optimum(T.a,T.b,T.t,T.p,T.q),transpose=B.sign<0)
                if self.layout.n!=self.lower:raise ArithmeticError('one-below count')
        return tuple(self.scale*z for z in self.layout.tile(i))


def main():
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    def number(z):
        return int(z,0) if z.lower().startswith(('0x','0b')) else int(z)
    for key in ('W','H','a','b','n'):parser.add_argument(key,type=number)
    parser.add_argument('--index',type=number,help='zero-based tile rank')
    parser.add_argument('--binary-output',action='store_true')
    ns=parser.parse_args()
    try:
        P=Pallet(ns.W,ns.H,ns.a,ns.b)
        ans=P.fits(ns.n)
        print({True:'fits',False:'impossible',None:'inconclusive'}[ans])
        if ns.index is not None:
            _need(ans and 0<=ns.index<ns.n,'an index requires a feasible request')
            print(*map(bin if ns.binary_output else str,P.tile(ns.index)))
    except ValueError as exc:parser.error(str(exc))


if __name__=='__main__':main()
