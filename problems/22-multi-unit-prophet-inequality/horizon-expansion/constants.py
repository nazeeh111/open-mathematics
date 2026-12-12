"""Rational inequalities for the entropy argument, using only the standard library."""
from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise SystemExit("Run without -O.")


def partial(x, n):
    return sum(x**j / factorial(j) for j in range(n + 1))


a, b, T = F(498, 1000), F(27, 10), F(4)
# Taylor upper bound for exp(-a*x^2-b*x) on [0,T], followed by a tail bound.
truncation = sum(
    (-1)**i * sum(comb(i, j) * a**j * b**(i-j) * T**(i+j+1) / (i+j+1)
                  for j in range(i+1)) / factorial(i)
    for i in range(99))
integral = truncation + 1 / (b * partial(T*b, 48))
assert integral < F(333, 1000)
cut = F(304, 10**6)
assert cut * partial(3*b, 48) > 1
mode = F(7982, 10000)
assert mode**2 * F(314, 100) > 2
k = 576
assert F(1, 4*k) + F(6001, 1000)**2 / (72*k) <= F(1, 500)
assert 6 + F(1, 2*k) <= F(6001, 1000)
bound = mode * (F(333, 1000) + b/(8*k)) + cut
assert bound < F(267, 1000)
c = F(1518, 10000)
assert partial(-F(1, 2) - 2*b*c, 21) > F(267, 1000)
d = F(15165, 100000)
assert 4*d*d > F(1, 12) and (4*d*d-F(1, 12))**2 > F(31, 720*k)
assert c-d > F(1, 10000)
print("Integral below 333/1000, tilted moment below 267/1000.")
print("Normalized shortfall above", c, "and half root below", d)
