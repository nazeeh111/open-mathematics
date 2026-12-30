"""Four exact optima with an even number of short layers.

Use recognize(A,B,x,y,n) for a Plan, or None outside this family.
The record certifies capacity. decide compares the original request n.
Coordinates are in physical units. Boxes exclude the upper endpoints.
The positive and weighted lists both allow direct zero-based indexing.
"""

from fractions import Fraction as F
from math import gcd
from typing import NamedTuple


def _valid_index(i,n):
    if type(i) is not int or not 0 <= i < n:
        raise IndexError("index outside list")


def _clip(x,n):
    return max(0,min(x,n))


class Plan(NamedTuple):
    r: int
    q: int
    scale: int
    width: int
    height: int
    transpose: bool

    @property
    def f(self):
        return 2*self.r-2

    @property
    def a(self):
        return self.q+1

    @property
    def b(self):
        return self.q+2

    @property
    def t(self):
        return self.r+1

    @property
    def c(self):
        return self.a-self.r

    @property
    def D(self):
        return (self.a+self.b)*self.r-self.a

    @property
    def E(self):
        return self.a**2+1

    @property
    def W(self):
        return self.q*self.t*self.b+1

    @property
    def target(self):
        return (self.f*self.q+self.a)*self.t

    @property
    def values(self):
        """Product, row projection, placement optimum, whole tiles.

        The column projection also attains target. The row direction
        is always parallel to the longer wall.
        """
        N = self.target
        return N,N-F(2,self.E),N-F(2*self.r,self.D),N-1

    @property
    def masses(self):
        K,L = F(2*self.a,self.D),F(2*self.c,self.D)
        return K,L,1-K,self.r*(1-K)

    def _tile(self,x,y,long):
        g = self.scale
        w,h = (self.b,self.a) if long else (self.a,self.b)
        if self.transpose:
            return y*g,x*g,h*g,w*g
        return x*g,y*g,w*g,h*g

    def whole(self,i):
        """One tile of an ordinary packing of target-1 tiles."""
        _valid_index(i,self.target-1)
        k = self.q*self.t
        if i < k*self.f:
            y,x = divmod(i,k)
            return self._tile(x*self.b,y*self.a,True)
        return self._tile((i-k*self.f)*self.a,self.f*self.a,False)

    def _prefix(self,x,long):
        """Common-residue prefix of the two interval profiles."""
        if x < 0:
            return 0,0
        K,L,V,B = self.masses
        if long:
            m,s = divmod(x,self.b)
            t = F(2,self.D)*_clip(m-(self.a-s)+1,self.c) if s else 0
            u = V*min(self.r,m//self.q) if not s else 0
            return (m+1)*L+t,(m+1)*B-u
        m,s = divmod(x,self.a)
        t = F(2,self.D)*_clip(m-s,self.a) if s < self.c else 0
        u = V if s >= self.c and self.a*(self.a-s)-1 <= m else 0
        return (m+1)*K-t,(m+1)*V+u

    def _coeff(self,k):
        """Coefficients of the vertical, unshifted and shifted lists."""
        K,L,V,B = self.masses
        f = self.f
        g = L/(K+L)
        if k == f:
            alpha = (1-g/2)/f
        elif k%2:
            alpha = g/f
        else:
            alpha = (2-g)/(f*(2 if k == 0 else 1))
        u = F(2*(k%2),f)
        beta = (1-(K+L)*alpha-B*u)/(V+B)
        # Totals on the k indices strictly before k.
        old_u = F(2*(k//2),f)
        old_a = ((k-1+(g/2 if k%2 == 0 else 1-g/2))/f if k else 0)
        old_b = (k-(K+L)*old_a-B*old_u)/(V+B)
        z = F(k,f)-old_a,old_u+u-old_b
        x = alpha-z[0],u+beta-z[1]
        return (alpha,beta),x,z

    @property
    def slots(self):
        return (self.f+1)*(2*(self.W-self.b+1)+self.W-self.a+1)

    def weighted(self,i):
        """Physical (x,y,w,h,weight). Fixed-size lists include zero weights."""
        _valid_index(i,self.slots)
        m = self.W-self.b+1
        k,s = divmod(i,2*m+self.W-self.a+1)
        long = s < 2*m
        shift = int(m <= s < 2*m)
        x = s % m if long else s-2*m
        C = self._coeff(k)[1+shift if long else 0]
        y = k*self.a+shift
        X,Y = self._prefix(x,long)
        x0,y0 = self._prefix(x-1,long)
        weight = C[0]*(X-x0)+C[1]*(Y-y0)
        return (*self._tile(x,y,long),weight)

    def row(self,k):
        """Three (start, horizontal flag, weight) entries on the short axis."""
        _valid_index(k,self.f+1)
        q,a,g = self.q,self.a,self.scale
        lam = F(q*a,self.E)
        V = a if k%2 == 0 else (self.b*lam if k == 1 else 0)
        total = ((k+1)//2)*a+(self.b*lam if k > 1 else 0)
        Z = F(q,a)*total+lam*min(k,2)/a
        X = q*self.t-F(q,a)*V-Z
        return ((g*k*a,True,X),(g*(k*a+1),True,Z),(g*k*a,False,V))

    def column(self,short,i):
        """One projected (start, length, weight) entry along the long axis."""
        if type(short) is not bool:
            raise ValueError("boolean orientation required")
        _valid_index(i,self.a*self.t if short else self.r*self.q*self.t)
        if short:
            k,j = divmod(i,self.a)
            return self.scale*(k*self.q*self.b+j*self.a),self.a*self.scale,1
        k,j = divmod(i,self.q*self.t)
        x = j*self.b+int(j >= (k+1)*self.q)
        return x*self.scale,self.b*self.scale,F(self.f,self.r)

    def _prices_x(self,z):
        k,x = divmod(z,self.b)
        P = k+F(self.r*int(x>0)+(2*self.r-1)*max(0,x-1),self.D)
        m,y = divmod(z,self.a)
        R = m+F((2*self.r-1)*y+max(0,y-self.c),self.D)
        return 2*P-R,R-P

    def _prices_y(self,z):
        a,f = self.a,self.f
        ends = int(z >= a)+int(z > f*a+1)
        marks = _clip((z-1)//a,f)
        n = _clip(z//a-1,f-1)
        k = n+1
        early = _clip(z-1-k*a,k-1) if k < f else 0
        return ends+n+F(early,f-2),ends+marks

    def price(self,x,y,X,Y,*,single=False):
        """Cost of an integer-endpoint box in the original physical units."""
        if any(type(z) is not int for z in (x,y,X,Y)):
            raise ValueError("integer endpoints required")
        if self.transpose:
            x,y,X,Y = y,x,Y,X
        if not (0 <= x <= X <= self.width and 0 <= y <= Y <= self.height):
            raise ValueError("box outside pallet")
        x,y,X,Y = (z//self.scale for z in (x,y,X,Y))
        if single:
            def score(z):
                m = z//self.b
                return max(self.a*m,z-m-1) if (m+1)*self.a<=z else self.a*m
            return F((score(X)-score(x))*(score(Y)-score(y)),self.q*self.a)
        a,b = self._prices_x(x)
        A,B = self._prices_x(X)
        i,j = self._prices_y(y)
        I,J = self._prices_y(Y)
        return (A-a)*(I-i)+(B-b)*(J-j)


def recognize(A,B,x,y,n):
    """All five fields must be positive integers in original units."""
    if any(type(z) is not int or z<=0 for z in (A,B,x,y,n)):
        raise ValueError("positive integer input required")
    g = gcd(x,y)
    a,b = sorted((x//g,y//g))
    w,h = max(A,B),min(A,B)
    if b != a+1:
        return None
    f,s = divmod(h//g-b,a)
    if s or f%2 or not 4 <= f <= a-1:
        return None
    P = Plan(f//2+1,a-1,g,w,h,A<B)
    return P if P.W == w//g else None


def verify(A,B,x,y,n,plan):
    """Check exact capacity, including for an infeasible request."""
    if type(plan) is not Plan or len(plan) != 6 or type(plan.transpose) is not bool:
        return False
    if any(type(u) is not int for u in plan[:-1]):
        return False
    if plan != recognize(A,B,x,y,n):
        return False
    K,L,V,D = plan.masses
    q,t,a = plan.q,plan.t,plan.a
    cost,row,frac,whole = plan.values
    weight = (q*t+1)*L+2*q*t*D+(t*a-1)*K+t*a*V
    return (weight == frac == plan.price(0,0,A,B)
            and cost == plan.price(0,0,A,B,single=True)
            and row == q*t*(plan.f+1)+F(q*t*plan.b+plan.f+2,plan.E)
            and whole < frac < row < cost)


def decide(A,B,x,y,n):
    """True, False, or None outside the theorem."""
    plan = recognize(A,B,x,y,n)
    if plan is None:
        return None
    if not verify(A,B,x,y,n,plan):
        raise ArithmeticError("capacity identities failed")
    return n < plan.target


def encode(A,B,x,y,n,plan):
    if not verify(A,B,x,y,n,plan):
        raise ValueError("invalid plan")
    width = max(A,B,x,y,n).bit_length()
    return ''.join(format(i,f'0{width}b') for i in (plan.r,plan.q))


def read(A,B,x,y,n,bits):
    plan = recognize(A,B,x,y,n)
    if type(bits) is not str or plan is None:
        return None
    return plan if bits == encode(A,B,x,y,n,plan) else None


if __name__ == '__main__':
    for q, r in ((4,3),(5,3),(6,4),(10,6)):
        a,b = q+1,q+2
        args = q*(r+1)*b+1,(2*r-2)*a+b,a,b
        P = recognize(*args,1)
        if not P or not verify(*args,P.target,P):
            raise ArithmeticError("example failed")
        print(args, *(str(z) for z in P.values))
