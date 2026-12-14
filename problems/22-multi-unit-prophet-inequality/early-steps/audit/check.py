"""Rational replay for the elementary first three horizon bounds.

Only the Python standard library is used.  Polynomial coefficients are
constructed by convolution.  The identities in Lean are checked by ring
normalization of the complete rational expansions.
"""
from fractions import Fraction as R
from functools import lru_cache
from itertools import accumulate, zip_longest
from math import comb, factorial


def check(test, explanation):
    if not test:
        raise ArithmeticError(explanation)


class Polynomial(tuple):
    """Coefficients in ascending powers."""

    def __new__(cls, *coeff):
        data = list(map(R, coeff))
        while len(data) > 1 and not data[-1]:
            data.pop()
        return tuple.__new__(cls, data)

    @staticmethod
    def lift(n):
        return n if isinstance(n, Polynomial) else Polynomial(n)

    def __add__(self, other):
        return Polynomial(*(a + b for a, b in zip_longest(
            self, self.lift(other), fillvalue=R(0))))

    __radd__ = __add__

    def __neg__(self):
        return Polynomial(*(-a for a in self))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        other = self.lift(other)
        c = [R(0)] * (len(self) + len(other) - 1)
        for i, a in enumerate(self):
            for j, b in enumerate(other):
                c[i + j] += a * b
        return Polynomial(*c)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n < 0:
            raise ValueError('negative exponent')
        result = Polynomial(1)
        for _ in range(n):
            result *= self
        return result

    def __truediv__(self, d):
        return self * (R(1) / d)

    def __call__(self, t):
        result = 0
        for a in reversed(self):
            result = result * t + a
        return result

    def derivative(self):
        return Polynomial(*(j * a for j, a in enumerate(self) if j))


X = Polynomial(0, 1)


def bernstein(p, l, r):
    """Homogenize p((l+r*y)/(1+y)) at the actual degree of p."""
    n = len(p) - 1
    c = sum(a * (l + r * X)**i * (1 + X)**(n-i) for i, a in enumerate(p))
    check(len(c) == n+1, 'vanishing right endpoint')
    return [a / comb(n, i) for i, a in enumerate(c)]


def costs():
    w, f = 3 * X**2, 2 * X**3
    g = 1 + f - w
    U = R('.081') * X**2 + R('.1137') * X**3
    V = R('.000025') * X + R('.00165') * X**4 + R('.00542') * X**5
    h = U(w) + g * U.derivative()(w) - f
    check(h[:2] == (0, 0), 'division by t^2')
    check(V(2) == R('.19989') and V(2) < R(1, 5), 'second boundary')
    check(4 * R(2, 3)**3 < R('1.09')**2, 'one slot entrance')
    cases = [(Polynomial(*h[2:]), [0, 517, 1000], [14885, 8603]),
             (V(w) + g * V.derivative()(w) - U(f),
              [0, 306, 550, 798, 1000], [339, 335, 2909, 2572]),
             (R('.175') * g - (R('1.09') - w) * f,
              [0, 500, 1000], [250000, 25000])]
    for poly, data, expected in cases:
        bounds = []
        for i, j in zip(data, data[1:]):
            a = bernstein(poly, R(i, 1000), R(j, 1000))
            bounds.append(int(10**8 * min(a) // 1))
        print('Bernstein', len(poly)-1, data, bounds)
        check(bounds == expected and min(bounds) > 0, 'cost residual coefficients')
    # Negative control. A smaller value than 0.175 need not work.
    bad = R('.15') * g - (R('1.09') - w) * f
    check(bad(R(1, 2)) < 0, 'incorrectly accepted smaller one-slot bound')


def charge_polynomials(m):
    x = X / m
    b = 1 + m*x
    d = 1 + m*x/2
    if m == 2:
        u = x/8 - x**2/24
        y = R('1.649') * (1 - u + u**2/2)
        r = 1 + x/2
        P = b**2/16 + b/2 + 16*r**2*(y-1) - 8*r
        H = R(1, 2)
        price = H + R('.145') * ((b+1)*R('1.387') - H*x)
        c = R('2.718')
    else:
        z = 3*x/4
        u = R(3, 4) * (z/2 - z**2/3 + z**3/4 - z**4/5)
        y = R('2.1171') * (1 - u + u**2/2)
        r = 1+z
        P = b**3/27 + b**2/3 + 3*(1+x)*b/2 + 64*(
            r**3*(y-1) - 3*r**2/4 - 9*(1+x)*r/32)
        H = R('.473') - R('.12') * x**2
        price = H + R('.202') * (b*R('1.099') + R('1.387') - H*x)
        c = R('7.389')
    j = 2*m-1
    A = b*(m*d**2 + m*(d-1)**2/3) - (price+m-1)*d**3
    B = c*sum(A**i * d**(3*(j-i))/factorial(i) for i in range(j+1)) - P*d**(3*j)
    return A, B


def prices():
    for m in (2, 3):
        for p in charge_polynomials(m):
            prefix = list(accumulate(p))
            lo = min(prefix)
            print('Power coefficients', m, 'degree', len(p)-1, 'prefix minimum',
                  lo, 'floor at scale 10^6', 10**6 * lo // 1)
            check(lo > R(1, 100), 'nonpositive prefix bound')
            check(lo == prefix[0] or m == 2, 'third step minimum')
            check(sum(a*X**i*(1-X) for i, a in enumerate(prefix[:-1])) +
                  prefix[-1] * X**(len(p)-1) == p, 'coefficient identity')


def exponential(t, j=16):
    """Taylor lower and geometric-tail upper bounds for exp(t)."""
    check(0 <= t < j+2, 'Taylor domain')
    s = sum(t**i / factorial(i) for i in range(j+1))
    return s, s + t**(j+1) / factorial(j+1) / (1 - t / (j+2))


def constants():
    for t, b in [('1.099', '3'), ('1.387', '4'), ('.917', '2.5'),
                 ('1.61', '5'), ('1.8', '6'), ('.6932', '2')]:
        check(exponential(R(t))[0] > R(b), 'logarithm')
    for t, b in [('.5', '1.649'), ('.75', '2.1171'), ('1.192', '3.296'),
                 ('1.167', R(81, 25))]:
        check(exponential(R(t))[1] < R(b), 'exponential upper')
    for t, b in [('1', '2.718'), ('2', '7.389')]:
        check(exponential(R(t))[0] > R(b), 'exponential lower')
    check(exponential(R(1))[1] < 3, 'positive tilt coefficient')
    print('Logarithm and exponential bounds passed')


def moment(k, m, z, discount):
    a = R(k, k+m)
    A = a + (1-a)*discount

    @lru_cache(None)
    def walk(i, j):
        if i == 0:
            return z**j
        if j == 0:
            return A**i
        return a*walk(i-1, j) + (1-a)*walk(i, j-1)

    value = walk(k, m)
    spent = a**k * sum(comb(k+i-1, i)*(1-a)**i * z**(m-i) for i in range(m))
    forced = discount**(-m) * (A**(k+m) - a**k * sum(
        comb(k+i-1, i) * A**(m-i) * (A-a)**i for i in range(m)))
    check(value == spent + forced, 'stopped walk versus closed form')
    if k >= m:
        x, b = R(1, k), 1/a
        if m == 2:
            r = 1 + x/2
            p = b**2/16 + b/2 + 16*r**2*(r**k-1) - 8*r
        else:
            r = 1 + 3*x/4
            p = b**3/27 + b**2/3 + 3*(1+x)*b/2 + 64*(
                r**3*(r**k-1) - 3*r**2/4 - 9*(1+x)*r/32)
        check(value == a**(k+m)*p, 'factored moment')
    return value


def small():
    for k, m, z, d, H, c, logs, cap, v in [
        (1, 2, R(1, 3), R(1, 6), '.5', '.145', ('1.1', '1.8'), '1.167', R(25, 81)),
        (1, 3, R(1, 2), R(1, 6), '.419', '.18', ('.6932', '1.8'), '1.167', R(157, 512)),
        (2, 3, R(2, 5), R(1, 5), '.449', '.202', ('.917', '1.61'), '1.192', R(23693, 78125))
    ]:
        h, c = R(H), R(c)
        x, y = R(1, k), R(1, m)
        ceiling = R(1, 2) - (x+y-R(1, k+m))/12 + (x**3+y**3)/120
        check(ceiling <= h, 'entropy ceiling')
        v0 = moment(k, m, z, d)
        check(v0 == v, 'small stopped moment')
        u = h + c*(R(logs[0])*(1+m*x) + R(logs[1]) - h*x)
        check(u <= R(cap) and v * exponential(R(cap))[1] < 1, 'small tilt')
        print('Small case', (k, m), 'moment', v, 'price at most', u)
    for m in [2, 3]:
        for k in range(m, 65):
            moment(k, m, R(1, 6-m), R(1, 4))
    print('All 128 stopped walks through capacity 64 agree with the formula')


if __name__ == '__main__':
    costs()
    prices()
    constants()
    small()
    print('All checks passed')
