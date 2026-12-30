"""Packing where a full vertical line admits at most one tall tile.

Input lengths are positive integers. With a < b = a+u, assume
f = H//b >= 1, H//a = f+1 and u <= H-(f+1)*a < 2*u.
See four-trials.tex. The caller may exchange the two walls.
Coordinates use the original units. Tile indices start at zero.
Use bounds for an optimum and classify for a decision.
Use verify to check a proposed feasible plan against the input.
No loop ranges over the tiles, rows, or lengths in the solver.
"""
from dataclasses import dataclass
from typing import NamedTuple


def _ceil(x, y):
    return -(-x // y)


def _chain(points):
    """Upper boundary of the hull. Input is sorted by x."""
    out = []
    for x, y in points:
        if out and x == out[-1][0]:
            if y != out[-1][1]:
                raise ArithmeticError("duplicate hull abscissa")
            continue
        while len(out) >= 2:
            i, j = out[-2]
            v, z = out[-1]
            if (y-z)*(v-i) < (z-j)*(x-v):
                break
            out.pop()
        out.append((x, y))
    return out


def _floors(N, a, q, t):
    """Upper hull of floor((a*x+t)/q) for 0<=x<=N.

    Remove an integral affine function. In the remaining monotone
    sequence, keep the first occurrence of each positive ordinate.
    Those abscissas are negated floors in reversed order, with the
    next Euclidean denominator. The explicit stack avoids interpreter
    recursion limits on long continued fractions.
    """
    history = []
    while True:
        b, r = divmod(a, q)
        j, s = divmod(t, q)
        z = (r*N+s)//q
        history.append((N, b, j, z))
        if z == 0:
            points = []
            break
        N, a, q, t = z-1, q, r, s-q*z
    while history:
        n, b, j, z = history.pop()
        old = [(0, 0)]
        old.extend((-v, z-i) for i,v in reversed(points))
        old.append((n, z))
        points = _chain((x, y+b*x+j) for x,y in old)
    return points


def _maxgain(a, u, z, m, B):
    if B < 0:
        return -1
    if B == 0:
        return m*(z//a)
    hull = _floors(B, u, a, z)
    for (l,v), (r,y) in zip(hull, hull[1:]):
        if m*l <= B <= m*r:
            return m*v + ((B-m*l)*(y-v))//(r-l)
    raise ArithmeticError("mean outside hull")


def _groups(a, u, z, m, B, T):
    """Find positive gains adding to T under the adjacency charge.

    A group (g,t) denotes t positive layers, each with gain g.
    Return at most three groups, or None if no admissible list exists.
    """
    if T <= 0:
        return ()
    hull = [(x+1, -y) for x,y in _floors(T-1, -a, u, z-a)]
    if T == 1:
        return ((1,1),) if hull[0][1] <= B else None
    for (x,v), (y,w) in zip(hull, hull[1:]):
        lo = _ceil(T, y)
        hi = min(T//x, m)
        if hi < lo:
            continue
        for t in (lo, hi, (m+1)//2, (m+2)//2):
            if not lo <= t <= hi:
                continue
            cost = v*t + _ceil((T-x*t)*(w-v), y-x)
            if cost + max(0, 2*t-m-1) > B:
                continue
            h, r = divmod(T-x*t, y-x)
            parts = ((x, t-h-int(r>0)), (x+r, int(r>0)), (y,h))
            return tuple((value,n) for value,n in parts if n)
    return None


class Grid(NamedTuple):
    x: int
    y: int
    columns: int
    rows: int
    width: int
    height: int

    @property
    def count(self):
        return self.columns*self.rows

    def tile(self, k):
        if type(k) is not int or not 0 <= k < self.count:
            raise IndexError(k)
        j,i = divmod(k, self.columns)
        return self.x+i*self.width, self.y+j*self.height, self.width, self.height


@dataclass(frozen=True)
class Strip:
    a: int
    u: int
    f: int
    W: int

    def __post_init__(self):
        if any(type(n) is not int or n <= 0 for n in (self.a,self.u,self.f,self.W)):
            raise ValueError("positive integer dimensions required")
        if not (self.u <= self.H-self.m*self.a < min(self.a,2*self.u)):
            raise ValueError("input outside the one-tall-tile regime")

    @property
    def b(self):
        return self.a+self.u

    @property
    def H(self):
        return max(self.f*self.b,self.f*self.a+self.b)

    @property
    def m(self):
        return self.f+1

    @property
    def M(self):
        return self.W//self.b

    @property
    def w(self):
        return self.W%self.b

    @property
    def d(self):
        return _ceil(self.a-self.w,self.u)

    def two_grids(self):
        """Column prescription when a <= (f-1)*u. Return total and pure columns."""
        if self.a > (self.f-1)*self.u:
            return None
        k,v = divmod(self.W,self.a)
        h = min(k,v//self.u)
        return self.f*k+h,k-h

    def upper(self):
        """Tile upper bound, within one of the optimum."""
        direct = self.two_grids()
        if direct is not None:
            return direct[0]
        a,u,w,m,f,M,d = self.a,self.u,self.w,self.m,self.f,self.M,self.d
        if M < d:
            return m*M
        front = _maxgain(a,u,w,m,M-f)
        rows = _maxgain(a,u,w,f,M)
        columns = f-_ceil(f*d-M,f-1) if d < f-1 and M < f*d else 0
        return m*M+max(front,rows,columns)

    def trials(self, n):
        """All pure-column trials needed at a given count."""
        direct = self.two_grids()
        if direct is not None:
            return (direct[1],)
        G = n-self.m*self.M
        trials = [0, self.d, self.d+1, self.f-G+1] if self.f>=2 else [0]
        return tuple(j for j in dict.fromkeys(trials) if 0 <= j*self.a <= self.W)

    def try_columns(self, n, j):
        """Test one prescribed number j of pure columns."""
        if type(n) is not int or n < 0 or type(j) is not int or not 0 <= j*self.a <= self.W:
            raise ValueError("invalid target or pure-column count")
        B,z = divmod(self.W-j*self.a, self.b)
        groups = _groups(self.a,self.u,z,self.m,B,n-self.f*j-self.m*B)
        if groups is None:
            return None
        plan = Plan(self,j,groups)
        if not plan.valid(n):
            raise ArithmeticError("invalid layer calculation")
        return plan

    def feasible(self, n):
        """Return a plan of at least n tiles, or None."""
        if type(n) is not int or n < 0:
            raise ValueError("nonnegative integral target required")
        if n > self.upper():
            return None
        for j in self.trials(n):
            result = self.try_columns(n,j)
            if result is not None:
                return result
        return None

    def optimum(self):
        U = self.upper()
        for n in (U,U-1):
            if n < 0:
                break
            for j in self.trials(n):
                p = self.try_columns(n,j)
                if p is not None:
                    if p.count != n:
                        raise ArithmeticError("inconsistent optimal count")
                    return p
        raise ArithmeticError("the constructive one-tile interval was not attained")


@dataclass(frozen=True)
class Plan:
    strip: Strip
    pure: int
    groups: tuple

    @property
    def residual(self):
        s = self.strip
        return divmod(s.W-self.pure*s.a,s.b)

    @property
    def active(self):
        return sum(k for _,k in self.groups)

    @property
    def count(self):
        s = self.strip
        return self.pure*s.f+s.m*self.residual[0]+sum(g*k for g,k in self.groups)

    def valid(self, n):
        """Arithmetic certificate check. It does not consult the optimizer."""
        if type(self.strip) is not Strip:
            return False
        s = self.strip
        if type(n) is not int or n < 0:
            return False
        if type(self.pure) is not int or not 0 <= self.pure*s.a <= s.W:
            return False
        if type(self.groups) is not tuple or len(self.groups)>3:
            return False
        B,z = self.residual
        t = R = 0
        last = 0
        for pair in self.groups:
            if type(pair) is not tuple or len(pair)!=2:
                return False
            g,k = pair
            if type(g) is not int or type(k) is not int or g<=last or k<=0:
                return False
            last = g
            t += k
            R += k*_ceil(g*s.a-z,s.u)
        return t<=s.m and R+max(0,2*t-s.m-1)<=B and self.count>=n

    def _before(self, i):
        """Number of active layers, gain and cost before layer i."""
        s = self.strip
        a,u = s.a,s.u
        _,z = self.residual
        t = self.active
        h = min(t,s.m-t)
        used = min(h,(i+1)//2)+min(t-h,max(0,i-2*h))
        rem = used
        score = cost = 0
        for g,k in self.groups:
            v = min(rem,k)
            score += g*v
            cost += v*_ceil(a*g-z,u)
            rem -= v
        return used,score,cost

    def first(self, i):
        """First tile index in layer i. Layer m denotes the end."""
        s = self.strip
        if type(i) is not int or not 0<=i<=s.m:
            raise IndexError(i)
        return self.pure*s.f+i*self.residual[0]+self._before(i)[1]

    def vertical_grid(self):
        s = self.strip
        return Grid(0,0,self.pure,s.f,s.a,s.b) if self.pure else None

    def row(self, i):
        """Return the nonempty grids of layer i, ordered by x."""
        s = self.strip
        if type(i) is not int or not 0<=i<s.m:
            raise IndexError(i)
        B,w = self.residual
        _,old,c = self._before(i)
        seen,new,C = self._before(i+1)
        g,R = new-old,C-c
        t = self.active
        h = min(t,s.m-t)
        before = c+max(0,seen-h-1)
        x,y = self.pure*s.a,i*s.a
        out = []
        if before:
            out.append(Grid(x,y+s.u,before,1,s.b,s.a))
        x += before*s.b
        if g:
            out.append(Grid(x,y,R+g,1,s.a,s.b))
            x += (R+g)*s.a
        else:
            x += w
        if B-before-R:
            out.append(Grid(x,y,B-before-R,1,s.b,s.a))
        return tuple(out)

    def tile(self, index):
        if type(index) is not int or not 0<=index<self.count:
            raise IndexError(index)
        s = self.strip
        if index < self.pure*s.f:
            return self.vertical_grid().tile(index)
        lo,hi = 0,s.m
        while hi-lo>1:
            mid=(lo+hi)//2
            if self.first(mid)<=index:
                lo=mid
            else:
                hi=mid
        index -= self.first(lo)
        for grid in self.row(lo):
            if index<grid.count:
                return grid.tile(index)
            index -= grid.count
        raise ArithmeticError("inconsistent rank")


def _input(A,B,a,b):
    if any(type(k) is not int or k<=0 for k in (A,B,a,b)):
        raise ValueError("four positive integer lengths required")
    a,b=sorted((a,b))
    f,u=B//b,b-a
    rem=B-(f+1)*a
    if f<1 or B//a!=f+1 or not u<=rem<2*u:
        raise ValueError("height outside the one-tall-tile regime")
    return Strip(a,u,f,A)


def bounds(A,B,a,b):
    """Return (optimum count, plan), or (None, None) for an ineligible height."""
    if any(type(k) is not int or k<=0 for k in (A,B,a,b)):
        raise ValueError("four positive integer lengths required")
    try:
        strip=_input(A,B,a,b)
    except ValueError:
        return None,None
    plan=strip.optimum()
    return plan.count,plan


def classify(A,B,a,b,n):
    """Decision for one eligible ordering, with either original tile order.

    Changing the order of the two walls is left to the caller.
    There is no coprimality restriction. Returned tile coordinates use
    this wall ordering and may leave unused space at the top.
    """
    if type(n) is not int or n<=0:
        raise ValueError("five positive integer inputs required")
    return _input(A,B,a,b).feasible(n)


def verify(A,B,a,b,n,plan):
    """Check an arithmetic certificate of feasibility, without optimization.

    A shorter request uses the first n tiles. No claim of optimality
    is checked. The strip can leave unused height at the top.
    """
    if type(n) is not int or n<=0 or type(plan) is not Plan:
        return False
    try:
        strip=_input(A,B,a,b)
    except ValueError:
        return False
    if vars(plan).keys()!=Plan.__annotations__.keys() or type(plan.strip) is not Strip:
        return False
    fields=vars(plan.strip)
    if fields.keys()!=Strip.__annotations__.keys() or any(type(k) is not int for k in fields.values()):
        return False
    return plan.strip==strip and plan.valid(n)
