"""Exact certificate for the Gaussian test f(s)=184/(529-465s).

Run with Python 3. All comparisons use integers or rational numbers.
"""
from fractions import Fraction as F
from math import factorial


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def atan_partial(n, k):
    return sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(k+1))


# Machin's identity and alternating partial sums for arctan(1/n).
pi_lo = 16*atan_partial(5, 23) - 4*atan_partial(239, 24)
pi_hi = 16*atan_partial(5, 24) - 4*atan_partial(239, 23)
K_lo = F(39894228040143267793994605993438, 10**32)
K_hi = K_lo + F(1, 10**32)
require(0 < 2*pi_hi*K_lo**2 < 1 < 2*pi_lo*K_hi**2)

h = F(23, 8)
c = h*h - 1
r = (h-1)/(h+1)
log_lo = 2*sum(r**(2*j+1)/(2*j+1) for j in range(24))
moment_lo = 2*h*K_lo*log_lo/c

# Clear the denominators 2*j+1 in the integrated Taylor polynomials.
L = factorial(401)
weights = [L//(2*j+1) for j in range(201)]


def series(t):
    """At t>=0 return degrees 199,200 for exp(-t) and its integral
    average over t*u**2, 0<=u<=1, in the same order.
    """
    require(t >= 0)
    a, b = t.numerator, t.denominator
    power = value = denom = 1
    average = L
    for j in range(1, 201):
        # Use the common denominator b**j * j! (times L for the average).
        power *= -a
        denom *= b*j
        value = value*(b*j) + power
        average = average*(b*j) + power*weights[j]
    return (F(value-power, denom), F(value, denom),
            F(average-power*weights[200], L*denom), F(average, L*denom))


def normal(x):
    """Return lower and upper bounds for Q(x), and an upper bound for phi(x)."""
    require(x >= 0)
    _, exp_hi, avg_lo, avg_hi = series(x*x/2)
    require(0 < avg_lo <= avg_hi)
    return F(1, 2)-K_hi*x*avg_hi, F(1, 2)-K_lo*x*avg_lo, K_hi*exp_hi


def excess_hi(x, tail_lo):
    """Upper bound for A(x), including A(0)."""
    denominator = series(c*x*x/2)[0]
    require(denominator > 0)
    return (h*normal(h*x)[1]/denominator - tail_lo)/c


def upward(value):
    """Round each nonnegative summand up in units of 10^(-12)."""
    require(value >= 0)
    return -((-value*10**12)//1)


def upper_sum():
    n = 55
    x = [F((200*((F(21, 20)**i)-1))//1, 1000) for i in range(n+1)]
    require(x[0] == 0 and all(a < b for a, b in zip(x, x[1:])))
    tails = [normal(z)[:2] for z in x] + [(F(0), F(0))]  # infinity
    total = 0
    previous = F(0)
    for i, z in enumerate(x):
        q = F(2*i+1, 44)
        lo, hi = tails[i]
        width_hi = hi - tails[i+1][0]
        q_tail_lo, _, density_hi = normal(q)
        b_hi = density_hi - q*q_tail_lo
        require(width_hi > 0 and b_hi > 0)
        total += upward(2*width_hi*b_hi)
        total += upward((q-previous)*excess_hi(z, lo))
        previous = q
    return total


if __name__ == "__main__":
    upper = upper_sum()
    lower = (moment_lo*10**12)//1
    require(lower > 333419120000 and upper < 178261050000)
    require(lower-upper > 155158070000)
    print("In units of 10^(-12):")
    print("E[H W_1] lower bound  =", lower)
    print("E[G X] upper bound    =", upper)
    print("difference lower bound =", lower-upper)
    print("PASS: difference > 0.15515807 for every coupling.")
