"""Integer folds, rigorous trigonometric bounds and numerical Parseval tests."""
from fractions import Fraction as F
from math import cos, sin, pi, sqrt, factorial
from random import Random
from latin import prime, radius


def fold():
    checks = 0
    for p in range(3, 168, 2):
        if not prime(p):
            continue
        m = (p-1)//2
        for a in range(1, m+1):
            Y = [radius(a*x, p) for x in range(1, m+1)]
            for b in range(a, m+1):
                Z = [radius(b*x, p) for x in range(1, m+1)]
                A = sum(abs(y-z) for y, z in zip(Y, Z))
                B = sum(abs(2*y+2*z-p) for y, z in zip(Y, Z))
                assert A+B == m*m and 3*A == (a != b)*m*(m+1)
                checks += 1
    print("Folded direct and reflected comparisons", checks)


def trig():
    # Alternating arctangent bounds in Machin's identity.
    def arctan(n, d):
        return sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(d))
    p_lo = 16*arctan(5, 10) - 4*arctan(239, 11)
    p_hi = 16*arctan(5, 11) - 4*arctan(239, 10)
    assert F("3.14159") < p_lo <= p_hi < F("3.14160")
    assert 3*F("0.57735")**2 < 1 < 3*F("0.57736")**2
    assert F("0.66388") < p_lo*(1-F("0.57736"))/2
    assert p_hi*(1-F("0.57735"))/2 < F("0.66390")

    def bounds(d):
        x = d * F("0.66389")
        assert x < 6
        small = F(6**27, factorial(27)) + F(d, 10**5)
        for par in (0, 1):
            s = sum((-1)**(j//2)*x**j/factorial(j) for j in range(par, 27, 2))
            yield abs(s)-small, abs(s)+small
    assert all(l > F("0.616") for l, _ in bounds(1))
    tail = p_hi**2/6-1
    for d, z in zip([2, 3, 4, 6, 8], [972, 914, 886, 748, 829]):
        assert all(u < F(z, 1000) for _, u in bounds(d))
        tail -= F(1000-z, 1000*d*d)
    assert tail < F("0.612")
    print("Interval bounds certified by rational arithmetic")


def parseval():
    rng = Random(20261220)
    lam = pi*(1-1/sqrt(3))/2
    count = 0
    for p in (3, 5, 7, 11, 17, 23, 43):
        v = [x/p for x in range(p)]
        for _ in range(5):
            rng.shuffle(v)
            for d in range(1, p):
                b = [cos(pi*d*t) for t in v]
                u = [sum(x*cos(2*pi*((d*r*j) % p)/p + lam*d) for j, x in enumerate(b))
                     for r in range(p)]
                low, high = sorted([cos(d*lam)**2, sin(d*lam)**2])
                assert low-1.e-10 <= 2*sum(t*t for t in u)/(p*p) <= high+1.e-10
                if d == 1:
                    assert abs(u[0]) <= 1+1.e-10
                count += 1
    print("Numerical cosine and sine projection tests", count)


if __name__ == "__main__":
    fold()
    trig()
    parseval()
