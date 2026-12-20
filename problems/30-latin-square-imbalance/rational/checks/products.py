"""Largest-prime grouping and lower bound for the convolution powers.

Use ordinary finite products. All identities except the sine coefficient
check use exact integer or rational arithmetic.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod, sin, pi
from quotients import ALPHA


def factors(n):
    result = []
    q = 2
    while n > 1:
        if n % q == 0:
            n //= q
            result.append(q)
        else:
            q += 1
    return result


def check(B, order, low):
    table = {i: factors(i) for i in range(1, B+1)}
    primes = [i for i, a in table.items() if len(a) == 1 and i >= low]
    data = [i for i, a in table.items() if a and a[-1] >= low]
    # Test with arbitrary integer weights that can be negative.
    f = {i: (i*23+4) % 17-8 for i in data}
    direct = defaultdict(int)
    for row in product(data, repeat=order):
        direct[prod(row)] += prod(f[i] for i in row)
    grouped = defaultdict(int)
    terms = defaultdict(lambda: defaultdict(int))
    for ps in product(primes, repeat=order):
        allowed = [[a for a in range(1, B//p+1) if not table[a] or table[a][-1] <= p]
                   for p in ps]
        for a in product(*allowed):
            M = prod(a)
            value = prod(f[x*y] for x, y in zip(a, ps))
            grouped[M*prod(ps)] += value
            terms[M][ps] += value
    assert direct == grouped
    l1 = sum(F(abs(y), x) for x, y in direct.items())
    after = sum(F(abs(y), M*prod(ps)) for M, A in terms.items() for ps, y in A.items())
    assert l1 <= after
    # A direct computation of the linear coefficient in the lower proof.
    # Orthogonality of roots of unity is exact at this degree.
    size = 1+max(len(a) for a in table.values())
    vals = [sin(2*pi*ALPHA*n) for n in range(B+1)]
    coef = sum(vals[p]**2/p for p in primes)
    moment = 0
    for j in range(size):
        from cmath import exp
        z = exp(2j*pi*j/size)
        poly = sum(vals[n]/n*prod(z*vals[p] for p in table[n]) for n in data)
        moment += z.conjugate()*poly/size
    assert abs(coef-moment) < 1e-10
    print(f"cutoff={B} degree={order} prime_min={low} ordered={len(data)**order}"
          f" outputs={len(direct)} grouping_bound={l1 <= after}")


if __name__ == "__main__":
    for args in ((1, 0, 2), (4, 1, 2), (9, 3, 3), (16, 3, 2), (40, 2, 3)):
        check(*args)
