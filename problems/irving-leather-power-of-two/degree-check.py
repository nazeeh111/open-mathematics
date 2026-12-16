#!/usr/bin/env python3
"""Integer and polynomial tests for the four-partner bound. Python 3.10+."""
from fractions import Fraction as F
from math import isqrt
from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O.")


class Form(tuple):
    """Twice the coefficients of W_1,W_2,W_3 in a loss."""
    def __new__(cls, a, b, c):
        return super().__new__(cls, (a, b, c))

    def __add__(self, other):
        return Form(*(a+b for a, b in zip(self, other)))

    def __sub__(self, other):
        return Form(*(a-b for a, b in zip(self, other)))

    def __rmul__(self, n):
        return Form(*(n*a for a in self))


O, A, B, C = Form(0, 0, 0), Form(1, 0, 0), Form(0, 1, 0), Form(0, 0, 1)
W = [O, A, B, C]
h = [O, A, B-A, C-B]
a, b, c = h[1:]


def coeffs():
    """Tuples (multiplicity, loss, presence of the star multiplier x-1)."""
    def pivot(p, q, u):
        return [(1, p, 0), (1, q, 0), (1, u, 1)]

    def person(length, degree, index):
        d = W[degree]
        return pivot(2*length*(d-W[degree-index]),
                     2*length*(d-W[index-1]), 2*length*d)

    for d in range(1, 4):
        for i in range(1, d+1):
            yield f"length four d{d} i{i}", person(4, d, i), 1
    # At length three use Jensen separately for the central and other types.
    # At most four of six people can be of the central type in a mixed case.
    for d in range(1, 4):
        for i in range(1, d+1):
            if (d, i) != (3, 2):
                y = person(3, d, i)
                yield f"length three d{d} i{i}", y, 1
                yield f"mixture with d{d} i{i}", 2*person(3, 3, 2) + y, 3
    yield "all central", pivot(6*(C-A), 6*(C-A)+c, 6*C+c), 1

    # Along a path through four swaps use a single branch if either
    # intermediate event has one output slot or both new actors continue.
    for j in (2, 3):
        p = (C-A) + c + W[j] + A + 2*c
        q = (C-A) + C + h[j] + A + 5*c
        u = 2*C + W[j] + A + 7*c
        yield f"one output degree {j}", pivot(p, q, u), 1

    p = 2*(C-A) + 4*c
    q = 2*(C-A) + 2*C + 10*c
    u = 4*C + 12*c
    yield "both continue", pivot(p, q, u), 1

    # Otherwise branch jointly. The opposite intermediate has one
    # participant of degree two at its last change. Another actor outside
    # the first swap occurs twice in its future.
    p = 2*(C-A) + b + 3*c
    q = 2*(C-A) + B + C + 7*c + 2*(b-c)
    u = 3*C + B + 9*c + 2*(b-c)
    v = 2*p + 2*(a-c)
    yield "joint branch", [(2, q, 0), (2, u, 1), (1, v, 0)], 1


SCALE = 10**8


def eighth_root_ceiling(numerator, denominator):
    """Return the least k with (k/SCALE)^8 >= numerator / denominator."""
    m = (numerator*SCALE**8 + denominator-1)//denominator
    k = isqrt(isqrt(isqrt(m)))
    return k if k**8 == m else k+1


@lru_cache(maxsize=None)
def upper(loss, star, i, j):
    """Bound (x-1)^star exp(-loss) for i/j <= u <= (i+1)/j.

    Here 1+x=2/u^4. Use only monotonicity of individual factors of
    the eighth power. This includes u=0 by continuous extension.
    """
    l, m, n = loss
    power = 8*(l+m+n)-32*star
    assert power >= 0
    num, den = (i+1)**power, j**power
    if star:
        num *= (2*(j**4-i**4))**8
        den *= j**32
    for p, q, exponent in [
        (4, 0, -l), (8, 1, -m), (12, 2, -n)
    ]:
        # (p-q*u^8)^exponent
        e = i if exponent >= 0 else i+1
        top = p*j**8-q*e**8
        bottom = j**8
        if exponent < 0:
            top, bottom = bottom, top
        num *= top**abs(exponent)
        den *= bottom**abs(exponent)
    return eighth_root_ceiling(num, den)


def branch_check():
    for name, terms, rhs in coeffs():
        todo = [(0, 1)]
        cells = depth = peak = 0
        while todo:
            i, j = todo.pop()
            value = sum(k*upper(f, s, i, j) for k, f, s in terms)
            if value >= SCALE*rhs:
                assert j < 2**20, (name, i, j, value, rhs)
                todo.extend([(2*i, 2*j), (2*i+1, 2*j)])
                continue
            peak = max(peak, (value+rhs-1)//rhs)
            cells += 1
            depth = max(depth, j.bit_length()-1)
        print(name, cells, depth, peak)


class Poly(tuple):
    """Rational coefficients starting at degree zero."""
    def __new__(cls, *a):
        a = list(a) or [0]
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        return super().__new__(cls, map(F, a))

    def __neg__(self):
        return Poly(*(-c for c in self))

    def __add__(self, other):
        b = poly(other)
        d = [F(0)]*max(len(self), len(b))
        for p in (self, b):
            for i, c in enumerate(p):
                d[i] += c
        return Poly(*d)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        b = poly(other)
        d = [F(0)]*(len(self)+len(b)-1)
        for i, c in enumerate(self):
            if c:
                for j, v in enumerate(b):
                    if v:
                        d[i+j] += c*v
        return Poly(*d)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert type(n) is int and n >= 0
        if n == 0:
            return Poly(1)
        if n == 1:
            return self
        half = self ** (n//2)
        square = half*half
        return square*self if n % 2 else square


def poly(x):
    return x if isinstance(x, Poly) else Poly(x)


variable = Poly(0, 1)


def yes(name, p, *, bounded=False, equality=False):
    if bounded:
        # Here p was formed at t=2+v, 0 <= v <= 3/5. Substitute
        # v=(3/5)u/(1+u), clearing denominators.
        from math import comb
        d = len(p)-1
        a = [F(0)]*len(p)
        for i, v in enumerate(p):
            c = v*F(3, 5)**i
            for j in range(d-i+1):
                a[i+j] += c*comb(d-i, j)
        p = Poly(*a)
    assert min(p) >= 0, (name, 'negative', [i for i, c in enumerate(p) if c < 0])
    if equality:
        assert not any(p), name
    else:
        if name == 'singles 0 0':
            assert p[0] == 0 and any(p), name
        else:
            assert p[0] > 0, name
        if bounded:
            assert len(p) == d+1, name
    kind = 'identity' if equality else 'strict' if p[0] else 'zero at t=2'
    print(name, kind, len(p)-1)


def setup(t):
    x, T = t-1, t*F(1, 2)
    r = T-1
    z, w = T*T+t*t-1, T*T+t-1
    f, g = 2*t*t-1, 3*t*t-2
    R8 = (g*z)**2
    S8 = [f**4*z**4, f**2*t**2*g*w**4]
    return x, T, r, z, w, f, g, R8, S8


def binary():
    t = 2+variable
    x, T, r, z, w, f, g, R8, S8 = setup(t)
    q = [z, w]
    # h is the excess of the squared two-variable factor.
    h = t*t-1
    yes("two shared", R8-((T*T+z)**2+2*h*T*T+h*h)**2, equality=True)
    for i in range(2):
        s = T*T+q[i]
        norm2 = (s+2*x*T+x*x)**2+2*r*(s+x*T)**2+(r*r+z)*s*s
        yes(f"shared single {i}", R8*S8[i]-norm2**4)
        for j in range(i+1):
            local = s*(T*T+q[j])+2*x*T*T+x*x
            yes(f"singles {i} {j}", S8[i]*S8[j]-local**8)


def unary(name, t, a, c, b, d8, *, actual_cross2=None, bounded=False):
    """Matrix entries a,c,b divided by a denominator with eighth power d8.

    If c is an upper bound on the off-diagonal entry's numerator,
    provide its actual square for the shared-variable comparison.
    """
    _, _, r, z, w, _, _, R8, S8 = setup(t)
    c2 = c*c if actual_cross2 is None else actual_cross2
    level = a*a+2*r*c2+(r*r+z)*b*b
    yes(name+" shared", R8*d8-level**4, bounded=bounded)
    for i, q in enumerate((z, w)):
        value = a+2*r*c+(r*r+q)*b
        yes(name+f" single {i}", S8[i]*d8-value**8, bounded=bounded)


def paths():
    t = 2+variable
    f = 2*t*t-1
    unary("free", t, t*t, t, 1, t**8)
    v = 2*t-1
    unary("short", t, v*v, v*t, t*t, v**8*f**2, bounded=True)
    u = F(6, 5)+variable
    t = u*u+F(29, 25)
    h, f = u*u+2*t*u+2*t-1, 2*t*t-1
    d = 2*(t-1)**2
    unary("matrix", t, (2*t-1)*h+u*u*d, t*h-u*d, h+d, h**8*f**2)
    t = 2*(1+variable)**2
    a, b, f = t*t+t-1, t, 2*t*t-1
    c = F(8, 5)*t*(1+variable)
    yes("cross term", c*c-a*b)
    unary("long", t, a, c, b, f**4, actual_cross2=a*b)


if __name__ == '__main__':
    branch_check()
    binary()
    paths()
