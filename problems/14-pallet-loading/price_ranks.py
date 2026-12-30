"""Exact indexed certificates for a family of optimal pallet price matrices.

Lengths and price box endpoints are integers, with the upper ends excluded.
Verifying a Plan certifies a capacity, independently of the requested count.
Use decide for a decision. There are no loops over variable board lengths,
tile counts, numbers of residue classes or matrix ranks.
"""
from fractions import Fraction
from typing import NamedTuple


def _numerators(t, kind, i=0):
    """Four positive numerators for one short interval, in order of long start."""
    if kind == 0:
        return 18*t+24, 6*t+3, 12*t+12, 3
    if kind == 1:
        return 12*t+21, 6*t+3, 6*t+8, 2*t+4
    if kind == 2:
        return 6*t+12, i, 6*t+11-3*i, 2*i-1
    if kind == 3:
        return 12*t+18, 4*t+2-i, 6*t+10+3*i, 2*t+2-2*i
    return 12*t+15, t+1, 9*t+10, 1


def _labels(x, t):
    """Numbers of A, B, C, D, E marks below x on the seed."""
    b = 3*t+2

    def half(y):
        return (min(t, y//3), int(y >= b), max(0, (y-b+2)//3),
                max(0, min(t, (y-b)//3)), int(y == 2*b))

    if x <= 2*b:
        return half(x)
    return tuple(2*v-z for v,z in zip(half(2*b),half(4*b-x)))


def _prefix(x, y, t, h):
    """Price in [0,x) by [0,y), in seed coordinates."""
    matrix = ((6*t+4,4*t,2*t,4*t+4,2*t),
              (4*t,4*t,4*t,0,2*t),
              (2*t,4*t,0,2*t,2*t),
              (4*t+4,0,2*t,2*t+4,0),
              (2*t,2*t,2*t,0,t))
    v,w = _labels(x,t),_labels(y,t)
    cost = sum(r*s*c for r,row in zip(v,matrix) for s,c in zip(w,row))
    b = 3*t+2
    i,j = min(h,(x%b)//3), min(h,(y%b)//3)
    numerator = h*cost + t*(h*min(i,j)-i*j)
    return Fraction(numerator,t*h*(6*t+8))


def _move(x, a, b, c, d):
    """Maximum target length among fitting sums. Each wall fits four longs."""
    return max(j*d+(x-j*b)//a*c for j in range(5) if j*b<=x)


class Plan(NamedTuple):
    t: int
    h: int
    a: int
    b: int
    width: int
    height: int

    @property
    def seed(self):
        return 3*self.t+2

    @property
    def target(self):
        return 16*self.t+10

    @property
    def optimum(self):
        t = self.t
        return Fraction(48*t*t+96*t+42,3*t+4)

    @property
    def rank(self):
        return self.h+2

    @property
    def occurrences(self):
        return 32*(3*self.t+2)

    def _project(self,x):
        return _move(x,self.a,self.b,3,self.seed)

    def price(self,x,y,X,Y):
        """Optimal cell price of a physical box."""
        if any(type(z) is not int for z in (x,y,X,Y)):
            raise ValueError('integer coordinates required')
        if not 0 <= x <= X <= self.width or not 0 <= y <= Y <= self.height:
            raise ValueError('box outside board')
        x,y,X,Y = map(self._project,(x,y,X,Y))

        def p(j,k):
            return _prefix(j,k,self.t,self.h)

        return p(X,Y)-p(X,y)-p(x,Y)+p(x,y)

    def _tile(self,x,y,horizontal):
        x = _move(x,3,self.seed,self.a,self.b)
        y = _move(y,3,self.seed,self.a,self.b)
        return (x,y,self.b,self.a) if horizontal else (x,y,self.a,self.b)

    def whole(self,i):
        """One occurrence in the optimal ordinary packing."""
        t,b = self.t,self.seed
        if type(i) is not int or not 0 <= i < self.target:
            raise IndexError('whole tile outside plan')
        if i < 4*t+2:
            return self._tile(0,3*i,True)
        i -= 4*t+2
        if i < b:
            return self._tile(b+3*i,0,False)
        row,col = divmod(i-b,3)
        return self._tile((col+1)*b,b+3*row,True)

    def occurrence(self,i):
        """One weighted occurrence and its positive rational weight."""
        t,b = self.t,self.seed
        if type(i) is not int or not 0 <= i < self.occurrences:
            raise IndexError('weighted tile outside plan')
        short,z = divmod(i,32)
        long,z = divmod(z,8)
        if short < t:
            x,kind,j = 3*short,0,0
        elif short == t:
            x,kind,j = 3*t,1,0
        elif short <= 3*t:
            j,k = divmod(short-t-1,2)
            x = b+3*j+k
            kind = 2+k
            j += 1
        else:
            x,kind,j = 2*b-2,4,0
        y = (0,3*t,b,b+1)[long]
        weight = Fraction(_numerators(t,kind,j)[long],36*t+48)
        if z&1:
            x = 4*b-3-x
        if z&2:
            y = 3*b-y
        tile = self._tile(y,x,True) if z&4 else self._tile(x,y,False)
        return tile,weight


def recognize(A,B,x,y,n,h=1):
    """Check both wall profiles and the requested rank h+2."""
    if any(type(z) is not int or z<=0 for z in (A,B,x,y,n,h)):
        raise ValueError('positive integers required')
    a,b = sorted((x,y))
    t,r = divmod(A//a-2,4)
    if a==b or r or not 1<=h<=t:
        return None
    for L in (A,B):
        if L//b != 4:
            return None
        if any((L-j*b)//a != ((4-j)*(3*t+2))//3 for j in range(5)):
            return None
    return Plan(t,h,a,b,A,B)


def verify(A,B,x,y,n,plan):
    """Verify the claimed formulas without expanding any intervals."""
    if type(plan) is not Plan or len(plan) != 6:
        return False
    if any(type(z) is not int or z<=0 for z in plan):
        return False
    if plan != recognize(A,B,x,y,n,plan.h):
        return False
    t = plan.t
    total = sum(sum(_numerators(t,k)) for k in (1,4))
    for k in (0,2,3):
        total += Fraction(t*(sum(_numerators(t,k,1))+sum(_numerators(t,k,t))),2)
    return (plan.price(0,0,A,B) == plan.optimum == Fraction(8*total,36*t+48)
            and plan.target < plan.optimum < plan.target+1
            and plan.occurrences == 32*(3*t+2)
            and plan.rank <= t+2)


def decide(A,B,x,y,n):
    """True or False on the family, otherwise None."""
    plan = recognize(A,B,x,y,n)
    if plan is None:
        return None
    if not verify(A,B,x,y,n,plan):
        raise ArithmeticError('rank plan invalid')
    return n <= plan.target


def encode(A,B,x,y,n,plan):
    """Two unsigned padded fields for a rank claim."""
    if not verify(A,B,x,y,n,plan):
        raise ValueError('invalid plan')
    k = max(A,B,x,y,n).bit_length()
    return ''.join(format(z,f'0{k}b') for z in plan[:2])


def read(A,B,x,y,n,bits):
    """Reconstruct the verified capacity certificate, or None on malformed bits."""
    k = max(A,B,x,y,n).bit_length()
    if type(bits) is not str or len(bits) != 2*k or any(c not in '01' for c in bits):
        return None
    t,h = (int(bits[j*k:j*k+k],2) for j in range(2))
    if min(t,h) <= 0:
        return None
    plan = recognize(A,B,x,y,n,h)
    return plan if plan is not None and plan[:2] == (t,h) and verify(A,B,x,y,n,plan) else None
