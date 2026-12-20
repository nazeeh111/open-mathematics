"""Independent finite response and collision checks for the modular lifting."""
from math import cos, gcd, pi, prod, sin, sqrt
from fractions import Fraction as F
from exchanges import base, ALPHA


def sign(x):
    return (x > 0)-(x < 0)


def compare(p):
    # Evaluate the signed linear functional using actual rank comparisons.
    _, _, Q, _ = base(p)
    branch = [sign(sin(pi*(2*x/p+ALPHA))) for x in range(p)]
    total = 0
    max_error = 0
    for u, v in ((2, 5), (3, 1), (4, 7), (5, 2), (7, 6), (1, 0)):
        nu = v*pow(u, -1, p) % p
        f = [branch[x]*(2*cos(2*pi*(nu*x % p)/p) if nu else 1)
             for x in range(p)]
        for h in range(2, p):
            z = pow(h, -1, p)
            direct = sum(f[x]*(sign(Q[x]-Q[h*x % p])+sign(Q[x]-Q[z*x % p]))
                         for x in range(1, p))/p
            estimate = 0
            if h == p-1:
                if nu == 0:
                    estimate = 2/sqrt(3)
            elif nu:
                for c in [h, z]:
                    d = nu*pow(c+1, -1, p) % p
                    d = min(d, p-d)
                    estimate += 2*sin(2*pi*d*ALPHA)/(pi*d)
            max_error = max(max_error, abs(direct-estimate))
            total += 1
    # Numerical regression threshold for this finite list only.
    assert max_error*p < 25
    print(f"p={p} signed comparisons={total} p*max_discrepancy={p*max_error:.6f}")


def check_lift():
    p = 1000000007
    images = {}
    started = 0
    for a, b in [(2, 3), (13, 4), (21, 5), (101, 7)]:
        for primes in [(2, 3), (2, 5), (5, 5), (7, 13)]:
            j = prod(primes)
            if gcd(j, a) != 1:
                continue
            for u in range(1, 31):
                if gcd(j, u) != 1:
                    continue
                freq = F(b*j, a*u)
                assert freq.denominator != 1
                k = b*j*pow(a*u, -1, p) % p
                assert min(k, p-k)*a*u >= p-b*j
                for d in range(1, 71):
                    w = F(d*u, j)
                    c = d*u*pow(j, -1, p) % p
                    c = min(c, p-c)
                    assert images.setdefault(c, w) == w
                    started += 1
    print(f"rational products={started} distinct lifts={len(images)}")


if __name__ == "__main__":
    for p in [11, 17, 31, 67, 89, 211, 503]:
        compare(p)
    check_lift()
