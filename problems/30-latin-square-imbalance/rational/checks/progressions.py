"""Test the progression expansion, the special l=b term and the box statistic.

The grid-to-integral tests check explicit finite error bounds.
The box means are diagnostics rather than estimates of an asymptotic rate.
"""
from math import gcd, pi, sqrt, cos, sin
from cmath import exp
from exchanges import ALPHA

A = ALPHA
theta = A/2


def saw(x):
    return x % 1 - 0.5


def primitive(x):
    z = x % 1
    return z*(z-1)/2


def C(x):
    return cos(2*pi*x)


def e(x):
    return exp(2j*pi*x)


def expansion(p):
    # Direct sawtooth sum on the grid, integral, and integrated Fourier sum.
    worst_grid = worst_series = 0.0
    tests = exceptional = 0
    for b in (1, 2, 3, 7, 13):
        inv = pow(p, -1, b)
        for a in range(b):
            for D, q in [(1, 1), (-5, 7), (5, 3), (6, 7), (7, 13), (9, 4), (14, 9), (23, 21)]:
                assert gcd(D, q) == 1
                r = D*pow(q, -1, p) % p
                k = (r*q-D)//p
                g = gcd(b, q)
                lo, hi = 23*p//100, 78*p//100
                assert inv*p % b == 1 % b
                assert (k+D*inv) % g == 0
                for phase in (0, A):
                    direct = sum(saw((r*x % p)/p+phase) for x in range(lo, hi)
                                 if x % b == a)/p
                    # This interval skips x=0, so the two sawtooth conventions agree.
                    def integral(t):
                        return g*g/(D*b*q)*primitive((D*t+q*phase+k*a)/g)
                    main = integral(hi/p)-integral(lo/p)
                    worst_grid = max(worst_grid, p*abs(direct-main)/(abs(D)+q))
                    # Sum over l directly to test the condition b | l q.
                    limit = 193
                    partial = 0
                    for l in range(1, limit+1):
                        if (l*q) % b:
                            continue
                        def term(t):
                            return b*C(l*(D*t+q*phase-D*inv*a)/b)/(2*pi**2*l*l*q*D)
                        partial += term(hi/p)-term(lo/p)
                    worst_series = max(worst_series,
                                       abs(partial-main)*limit*abs(D)*q/b)
                    tests += 1
                    exceptional += g != 1
    assert worst_grid <= 2 and worst_series < 1/pi**2+1e-8
    print(f"p={p} progressions={tests} shared_factors={exceptional} "
          f"grid_cost={worst_grid:.6f} tail_cost={worst_series:.6f}")


def boxes():
    for V in [3, 8, 23, 57, 113, 272]:
        U = 4*V
        out = 0
        pairs = 0
        loss = 0
        for u in range(U, 2*U):
            for v in range(V, 2*V):
                if gcd(u, v) > 1:
                    continue
                d, r = u-v, u+v
                w = -C(d*theta)*C(r*theta)
                direct = u*e(v*A)+v*e(u*A)
                phase = e(r*theta)*(r*C(d*theta)-1j*d*sin(2*pi*d*theta))
                loss = max(loss, abs(w+(C(u*A)+C(v*A))/2), abs(direct-phase)/u)
                a, b = u*A % 1, v*A % 1
                out += w*(min(a, b)-a*b)
                pairs += 1
        assert loss < 2e-11
        print(f"box={U}x{V} coprime={pairs} mean={out/(U*V):.8f}"
              f" limit={3/(2*pi**4):.8f}")


if __name__ == "__main__":
    for p in (53, 89, 181, 499, 1259):
        expansion(p)
    boxes()
