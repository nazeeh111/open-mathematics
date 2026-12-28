"""The modular inverse construction and the mixed vacancy obstruction.

The first axis in a record is the one with residue t, the second has
residue h*x. Indices start at zero and positions use normalized units.
"""
from dataclasses import dataclass

from cyclic import Grid, normalized
from staggered_grids import Staggered
from thin import floor_sum


def _split(k, n, j):
    """Sum of the first j parts of k, larger parts first."""
    return j*(k//n)+min(j,k%n)


class _Stacks(Staggered):
    """Use the same geometric searches with multiple tiles in a stack."""

    def __init__(self, record):
        a, b, h = record.a, record.b, record.h
        self.a, self.b, self.stack, self.d = a, b, h, h*b//a
        self.s, self.t, self.K = x, t, K = record.x, record.t, record.K
        self.width, self.height = (K*a+t)*b, (record.J*a+h*x)*b
        self.m = x*t//a-record.lower
        self.E = x*t-self.m*a
        self.count = record.count


class _Returns(_Stacks):
    """Section 8. The slopes change at the last return."""

    def __init__(self, record):
        super().__init__(record)
        self.q = q = self.E
        self.k, self.p = divmod(self.m,q)
        self.excess = z = (self.m+q-1)//q-self.K
        self.returns = (z+self.K-2)//(self.K-1)
        w = z*self.a//self.t+1
        self.cut, self.base = q*w, w*self.t
        self.small = self.k*self.a+1-self.base

    def stock(self, i, n):
        """Sum a prefix. On either part the differences take two adjacent values."""
        a, b = self.a, self.b

        def part(lo, hi, extra):
            if hi <= lo:
                return 0
            limit = (self.k+extra)*b
            if i <= self.cut:
                base = i*self.t//self.q
            else:
                demand = self.small+extra*a
                base = self.base+(i-self.cut)*demand//(self.s-self.cut)
            plus = self.F(i,hi)-self.F(i,lo)-(hi-lo)*base
            x0 = min(limit,base*b//a-i)
            x1 = min(limit,(base+1)*b//a-i)
            return (hi-lo-plus)*x0+plus*x1

        return part(0,min(self.p,n),True)+part(self.p,n,False)


class _Tables(_Stacks):
    """Sections 5 to 7. Here q is the number of steps of a layer."""

    excess = returns = 0

    def __init__(self, record):
        super().__init__(record)
        self.w = self.t*self.d % self.stack
        self.L = self.E*self.d-self.m

    def before(self, i):
        return 0


class _One(_Tables):
    """At most one width period per step. Includes the zero-count case."""

    def __init__(self, record):
        super().__init__(record)
        self.q = max(1,self.m)
        self.A = self.a-self.stack*self.s
        self.R = self.t-self.m*self.stack

    def P(self, j):
        return j*self.A+j*self.E//self.q

    def G(self, i, j):
        h, x = self.stack, self.s
        u = i*self.w+h*(i*(self.L-x*self.w)//(x*h))
        return min(u,self.d*(j*self.E//self.q)-j)

    def F(self, i, j):
        if not self.m:
            return i*j*self.t
        phi = min(i*self.R,self.P(j))
        return self.stack*i*j+phi+(-self.a*self.G(i,j)-phi)%self.stack

    def sum_f(self, i, n):
        if not self.m:
            return i*self.t*n*(n-1)//2
        p = i*self.q//self.s
        r = min(n,p+1)
        total = self.stack*i*n*(n-1)//2 + self.A*r*(r-1)//2
        total += floor_sum(r,self.q,self.E,0)+(n-r)*i*self.R
        for j in (p,p+1):
            if j < n:
                total += self.F(i,j)-self.stack*i*j-min(i*self.R,self.P(j))
        return total

    def stock(self, i, n):
        if not self.m:
            return 0
        return (self.d*self.F(i,n)-self.G(i,n))//self.stack


class _Many(_Tables):
    """At least two periods except possibly for the last step."""

    def __init__(self, record):
        super().__init__(record)
        self.q = min(self.E,(self.m+1)//2)
        self.pieces = sorted({0,self.m%self.q,self.E%self.q,self.q})

    def P(self, j):
        return self.a*_split(self.m,self.q,j)+_split(self.E,self.q,j)

    def G(self, i, j):
        u = self.L if i == self.s else i*self.w
        return max(0,u+self.d*_split(self.E,self.q,j)-_split(self.m,self.q,j)-self.L)

    def F(self, i, j):
        g = self.a*self.G(i,j)
        return self.stack*((i*self.P(j)+g*self.s)//(self.stack*self.s))-g

    def parts(self, i, n):
        """Intervals of edges on which both underlying lists are affine."""
        cuts = {0,n}
        for lo,hi in zip(self.pieces,self.pieces[1:]):
            if lo >= n:
                break
            hi = min(hi,n)
            cuts.add(hi)
            size = self.d*(_split(self.E,self.q,lo+1)-_split(self.E,self.q,lo))
            k = _split(self.m,self.q,lo+1)-_split(self.m,self.q,lo)
            rate = size-k
            end = self.G(i,hi)
            if rate and 0 < end < rate*(hi-lo):
                # Include the crossing edge as a one-edge interval.
                f = hi-end//rate
                cuts.update((f-1,f))
        cuts = sorted(cuts)
        return zip(cuts,cuts[1:])

    def sum_f(self, i, n):
        total = 0
        a, x, h = self.a, self.s, self.stack
        for lo,hi in self.parts(i,n):
            g = self.G(i,lo)
            gstep = self.G(i,lo+1)-g
            start = i*self.P(lo)+a*x*g
            step = i*(self.P(lo+1)-self.P(lo))+a*x*gstep
            length = hi-lo
            total += h*floor_sum(length,h*x,step,start)-a*(length*g+gstep*length*(length-1)//2)
        return total

    def stock(self, i, n):
        total = 0
        a, x, h = self.a, self.s, self.stack
        for lo,hi in self.parts(i,n):
            k = _split(self.m,self.q,lo+1)-_split(self.m,self.q,lo)
            dv = self.G(i,lo+1)-self.G(i,lo)
            slope = i*(self.P(lo+1)-self.P(lo))+a*x*dv
            base = h*(slope//(h*x))-a*dv
            plus = (self.F(i,hi)-self.F(i,lo)-(hi-lo)*base)//h
            v = (self.d*base-dv)//h
            count0 = min(k*self.b,max(0,v))
            count1 = min(k*self.b,max(0,v+self.d))
            total += (hi-lo-plus)*count0+plus*count1
        return total


@dataclass(frozen=True)
class Inverse:
    a: int
    b: int
    h: int
    x: int
    t: int
    J: int
    K: int
    lower: bool
    transpose: bool

    @property
    def count(self):
        a, b = self.a, self.b
        return (self.J*a+self.h*self.x)*(self.K*a+self.t)*b//a-self.lower

    def reader(self):
        m = self.x*self.t//self.a-self.lower
        E = self.x*self.t-m*self.a
        if m <= E:
            return _One(self)
        if m <= self.K*E:
            return _Many(self)
        return _Returns(self)

    def tile_at(self, index):
        g = self.reader().read(index)
        return Grid(g.y,g.x,g.h,g.w,1,1) if self.transpose else g


def bounds(A, B, u, v):
    """Either bound may be None when only part of the analysis applies."""
    W,H,a,b,_ = normalized(A,B,u,v,1)
    a,b = sorted((a,b))
    if a <= 1 or W % b or H % b or min(W,H) < a*b or b % a == 1:
        return None,None
    h = pow(b,-1,a)
    P,s = divmod(W//b,a)
    R,t = divmod(H//b,a)
    if not s or not t:
        return None,None
    e = s*t*b % a
    q = h*e
    N = W*H//(a*b)
    r, z = W%a, H%a
    excluded = e*b < min(r*z,(a-r)*(a-z))
    chosen = None
    for J,K,S,T,flip in ((P,R,s,t,True),(R,P,t,s,False)):
        if J == 1 and 0 < q < a-S and S*T//a > K*q and a-T > K*q:
            excluded = True
        if S % h:
            continue
        x = S//h
        M = x*T//a
        full = M <= e*K and x*(T*b%a) <= e*b
        returns = (1 <= e <= M and S+q < a and T+q < a and J <= K
                   and b >= a*x and M <= e*((K-1)*J+1))
        down = not (full or returns)
        if chosen is None or (chosen.lower and not down):
            chosen = Inverse(a,b,h,x,T,J,K,down,flip)
    if chosen is not None and not chosen.lower and excluded:
        raise ArithmeticError("conflicting bounds")
    if chosen is None and not excluded:
        return None,None
    return N-int(excluded),chosen


def verify(A,B,u,v,n,record):
    """Check the count and all fields. Verification never evaluates a layer."""
    normalized(A,B,u,v,n)
    if type(record) is not Inverse:
        return False
    fields = vars(record)
    if fields.keys() != Inverse.__annotations__.keys():
        return False
    if any(type(fields[k]) is not typ for k,typ in Inverse.__annotations__.items()):
        return False
    return record == bounds(A,B,u,v)[1] and n <= record.count
