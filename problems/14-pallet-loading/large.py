"""Large-board decision and random access to its group factorization.

The decision only uses arithmetic.  Plan.step jumps to a single bounded
rewrite, even if there are exponentially many rows or vacancies.  Coordinates
and sides of Plan refer to the normalized board in landscape orientation.
"""
from dataclasses import dataclass
from math import gcd, isqrt
from cyclic import footprint, normalized

BUDGET = 10**10


def large_decide(A, B, a, b, n):
    """Exact on the large-board promise. A failure of the promise is not a NO."""
    W, H, a, b, _ = normalized(A, B, a, b, n)
    if W * H < n * a * b:
        return False
    if a == b:
        return True
    base = BUDGET * a * b
    if min(W, H) < base or W * H < 5 * min(a,b) * base**2:
        raise ValueError("outside the large-board theorem")
    return W * H >= n * a * b + footprint(W, H, a, b)


def separated_obstruction(A, B, a, b, n):
    """A True result rejects. False makes no assertion of feasibility."""
    W, H, a, b, _ = normalized(A, B, a, b, n)
    k = W*H - n*a*b
    p = a*b
    if not 2 <= k < min(a,b):
        return False
    for a, b in ((a, b), (b, a)):
        if ((W%a,H%a,W%b,H%b) != (1,k,k,1)
                or min((a-1)*(a-k), (b-1)*(b-k)) <= k):
            continue
        u = a * pow(a, -1, b)
        # Positive direction costs u*(u-1). Negative direction costs
        # (p-u)*(p-u+1). Each affected phase has a different tile start.
        minimum = min(u*(u-1), (p-u)*(p-u+1))
        if (k-1)*minimum > n*p:
            return True
    return False


# A word is a tuple of pairs (0 for x or 1 for y, exponent).
def x(t):
    return ((0,t),)


def y(t):
    return ((1,t),)


def inverse(w):
    return tuple((kind,-u) for kind,u in reversed(w))


def comm(c, d):
    return x(c) + y(d) + x(-c) + y(-d)


def reduced(w, m):
    stack = []
    for axis, exponent in w:
        if stack and stack[-1][0] == axis:
            exponent += stack.pop()[1]
        if exponent % m:
            stack.append((axis,exponent % m))
    return tuple(stack)


@dataclass(frozen=True)
class Step:
    before: tuple
    after: tuple
    g: tuple
    c: int
    d: int

    def valid(self, a, b, state_limit=40, conjugator_limit=100):
        if (max(len(self.before),len(self.after)) > state_limit
                or len(self.g) > conjugator_limit):
            return False
        if not ((self.c == self.d == 0) or
                (0 < self.c < a*b and 0 < self.d < a*b)):
            return False
        rhs = self.g + comm(self.c,self.d) + inverse(self.g) + self.after
        return all(reduced(self.before,m) == reduced(rhs,m) for m in (a,b))

    def reflect(self, transpose=False):
        """Apply an anti-involution to a left conjugate step."""
        def act(w):
            if transpose:
                return tuple((1-axis, r) for axis,r in reversed(w))
            return tuple((axis, r if axis else -r) for axis,r in reversed(w))
        z = y(-self.d)
        if transpose:
            z = y(-self.c) + x(-self.d)
        g = act(self.after) + inverse(act(self.g)) + z
        c,d = (self.d,self.c) if transpose else (self.c,self.d)
        return Step(act(self.before), act(self.after), g, c, d)


def _signed(W,H,m):
    r,s = W%m,H%m
    if r+s <= m:
        return r,s,()
    return m-r,m-s,inverse(x(m-r)+y(m-s))


@dataclass(frozen=True)
class Rows:
    start: int
    width: int
    rows: int
    shift: int = 0
    prefix: tuple = ()

    @property
    def end(self):
        return self.start + self.width * self.rows

    def cuts(self,t):
        return max(0, min(self.rows,(t-self.start)//self.width))

    def common(self,other,t):
        """Count common positive row ends by the generalized CRT."""
        lo = max(self.start,other.start)
        hi = min(self.end,other.end,t)
        h = gcd(self.width,other.width)
        diff = other.start-self.start
        if hi <= lo or diff % h:
            return 0
        m = other.width//h
        first = self.start + self.width * (diff//h * pow(self.width//h,-1,m) % m)
        period = self.width*m
        return (hi-first)//period - (lo-first)//period

    def words(self,pos,take):
        """Product still to consume, and conjugator for the next take cells."""
        j,k = divmod(pos-self.start,self.width)
        left = self.width-k
        if not (0 <= j < self.rows and 0 <= take <= left):
            raise ValueError("request crosses a row end")
        base = self.prefix+y(self.shift+j)
        return (base + comm(left,1) + y(1) + comm(self.width,self.rows-j-1)
                + y(-1) + inverse(base), base+x(left-take))


def _stream(r,s,sign,trim,k,extra_width):
    height = s-trim
    used = r*height
    runs = []
    if used:
        runs.append(Rows(0,r,height,trim,sign))
    extra = k-used
    if extra:
        w = extra_width or extra
        if extra < 0 or extra%w:
            raise ArithmeticError("wrong residual area")
        runs.append(Rows(used,w,extra//w))
    return tuple(runs)


class Plan:
    """Two short row descriptions support rank/select on their merged row ends."""

    def __init__(self,W,H,a,b):
        if not (W >= H > 0 and 2 <= a < b and gcd(a,b)==1):
            raise ValueError("expected normalized W>=H, 2<=a<b and gcd(a,b)=1")
        self.W,self.H,self.a,self.b = W,H,a,b
        self.k = footprint(W,H,a,b)
        r,s,_ = _signed(W,H,b)
        self.transpose = r < s
        if self.transpose:
            W,H = H,W
        self.first, self.last = x(W)+y(H), y(H)+x(W)
        r,s,prefix = _signed(W,H,b)
        self.trim = max(0,(s-a)//a)*a
        self.trim_width, self.trim_g = r,prefix
        self.length = self.k-r*self.trim
        self.m = _stream(*_signed(W,H,a),0,self.length,0)
        self.n = _stream(r,s,prefix,self.trim,self.length,b)
        self.count = max(1,int(bool(self.trim))+self.rank(self.length))
        if self.count > 5*a:
            raise ArithmeticError("step bound exceeded")

    @property
    def panels(self):
        """Return simultaneous pieces and the (odd) number of panels."""
        r = min(isqrt(self.count-1)+1, self.H//(BUDGET*self.a*self.b))
        if r == 0 or self.W*self.H < self.count*(BUDGET*self.a*self.b)**2:
            raise ValueError("insufficient panel space")
        return r, ((self.count-1)//(r*r)+1) | 1

    def rank(self,t):
        return (sum(w.cuts(t) for w in self.m+self.n)
                - sum(u.common(v,t) for u in self.m for v in self.n))

    def cut(self,i):
        lo,hi = 0,self.length
        while lo < hi:
            mid = (lo+hi)//2
            if self.rank(mid) < i:
                lo = mid+1
            else:
                hi = mid
        return lo

    def _lift(self,s,t):
        def part(w,a,b):
            coeff = b*pow(b,-1,a)
            return tuple((j,z*coeff%(a*b)) for j,z in reduced(w,a))
        return part(s,self.a,self.b) + part(t,self.b,self.a)

    def _words(self,pos,take):
        def projected(runs):
            return next(run for run in runs if run.start <= pos < run.end).words(pos,take)
        s,g = projected(self.m)
        t,f = projected(self.n)
        return self._lift(s,t)+self.last,self._lift(g,f)

    def step(self,i,turned=False):
        if not 0 <= i < self.count:
            raise IndexError(i)
        j = i-int(bool(self.trim))
        if self.k == 0:
            u,v,g,c,d = self.first,self.last,(),0,0
        elif j < 0:
            u,g,c,d = self.first,self._lift((),self.trim_g),self.trim_width,self.trim
            v = self._words(0,0)[0] if self.length else self.last
        else:
            l,r = self.cut(j),self.cut(j+1)
            u,g = self._words(l,r-l)
            if i == 0:
                u = self.first
            v = self._words(r,0)[0] if r < self.length else self.last
            c,d = r-l,1
        step = Step(u,v,g,c,d)
        if self.transpose:
            step = step.reflect(transpose=True)
        if turned:
            step = step.reflect()
        return step
