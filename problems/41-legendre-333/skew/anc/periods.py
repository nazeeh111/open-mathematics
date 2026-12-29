"""Exact multiplication in the two period bases and small character tests."""
from functools import cache
from itertools import product
from math import gcd, prod, isqrt

if not __debug__:
    raise SystemExit("Run Python without -O.")

Z = [pow(2, k, 37) for k in range(36)]
assert len(set(Z)) == 36 and Z[12] == 26 and Z[24] == 10
H = (1, 10, 100, -1, -10, -100)


def det(a):
    a = [list(row) for row in a]
    sign = divisor = 1
    for j in range(len(a)-1):
        if not a[j][j]:
            i = next((i for i in range(j+1, len(a)) if a[i][j]), None)
            if i is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign *= -1
        v = a[j]
        for u in a[j+1:]:
            for k in range(j+1, len(a)):
                u[k] = (u[k]*v[j] - v[k]*u[j]) // divisor
        divisor = v[j]
    return sign*a[-1][-1]


def valuation(n, p):
    assert n and p > 1
    r = 0
    while n % p == 0:
        n //= p
        r += 1
    return r


def elementary(matrix, p, a, f):
    """Positive p-adic elementary divisors, each repeated f times.

    Eliminate all unit pivots, divide the remaining block by p and repeat.
    All arithmetic uses the original precision p^(a+1) or less.
    """
    q = p**(a+1)
    m = [[x % q for x in r] for r in matrix]
    exps = []
    for e in range(a+1):
        while m:
            pivot = next(((i,j) for i,row in enumerate(m)
                          for j,b in enumerate(row) if b % p), None)
            if pivot is None:
                break
            i,j = pivot
            row = m.pop(i)
            c = pow(row.pop(j), -1, q)
            for k,u in enumerate(m):
                b = (u.pop(j)*c) % q
                m[k] = [(y-b*z) % q for y,z in zip(u,row)]
            if e:
                exps.append(e)
        if not m:
            break
        q //= p
        m = [[y//p for y in r] for r in m]
    assert not m and sum(exps) == a
    assert all(exps.count(e) % f == 0 for e in set(exps))
    return exps[::f]


@cache
def matrix_indices(m):
    """Representatives of the H-orbits on the tensor product basis."""
    assert m in (37, 111)
    reps = Z[:6] if m == 37 else [(37+75*u) % 111 for u in Z[:12]]
    classes = [[h*j % m for h in H] for j in reps]
    assert sorted(sum(classes, [])) == [i for i in range(m) if gcd(i,m) == 1]
    return reps,classes


def matrix(t):
    m = len(t)
    reps,classes = matrix_indices(m)
    if m == 37:
        return [[sum(t[i-j]-t[-j] for j in r) for r in classes] for i in reps]
    # In the row with index 1, eliminate w^0. In the column with index i
    # eliminate z^0. The intersection was subtracted twice.
    return [[sum(t[i-j] - t[(i-37-j) % m] - t[37-j] + t[-j] for j in r)
             for r in classes] for i in reps]


@cache
def root(p, order):
    assert (p-1) % order == 0
    for k in range(2,p):
        x = pow(k, (p-1)//order, p)
        if x != 1:
            assert order in (3,37) and pow(x, order, p) == 1
            return x
    raise ArithmeticError("no root")


@cache
def char37(p, ray=False):
    if p % 37 != 1:
        return 0
    z = root(p, 37)
    powers = [pow(z,k,p) for k in range(37)]
    if ray:
        # Sum over squares, counting each twice, then use sum(z^i)=-1.
        g = (1+sum(powers[k*k % 37] for k in range(1,37))) % p
        assert g*g % p == 37
        a = (5+g)*pow(6+g,21,p) % p
        b = (5-g)*pow(6-g,21,p) % p
        value = a*pow(b,-1,p) % p
    else:
        # The exponent sum is 0 modulo 37. The common denominator
        # thus has trivial symbol. Evaluate the numerator directly.
        value = 1
        for k in range(1,37):
            value = (value * pow(1-powers[k], pow(k,4,37), p)) % p
    return powers.index(pow(value, (p-1)//37, p))


@cache
def order(a,m):
    v = a % m
    assert gcd(a,m) == 1
    j = 1
    while v != 1:
        v = (a*v) % m
        j += 1
    return j


def trial(n):
    return n >= 2 and (n == 2 or n%2 and
                       all(n%k for k in range(3, isqrt(n)+1, 2)))


def prime_table(rows):
    """Lucas's criterion, bottom up. Small primes use trial division."""
    certified = set()
    def accept(q):
        if q not in certified:
            assert type(q) is int and q <= 100000 and trial(q), q
            certified.add(q)
    for p,b,fs in rows:
        assert type(p) is int and type(b) is int and p > 100000 and p not in certified
        assert prod(fs) == p-1 and pow(b, p-1, p) == 1
        for q in set(fs):
            accept(q)
            assert gcd(pow(b,(p-1)//q,p)-1,p) == 1
        certified.add(p)
    return accept
