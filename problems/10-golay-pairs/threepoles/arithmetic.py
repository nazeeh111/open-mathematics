"""Exceptional rotation magnitudes for odd part 85, with three nondyadic entries."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Keep Python assertions enabled")

M = 85


def odd(n):
    return n // (n & -n)


def primes(n):
    assert n > 0 and n % 2
    for p in range(3, isqrt(n) + 1, 2):
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
    if n > 1:
        yield n


def norm_part(x):
    return odd(x.numerator**2 + x.denominator**2)


def options(top, bound):
    for d in range(5, top + 1):
        D = odd(d)
        if D == 1 or any(p % 4 == 3 for p in primes(D)):
            continue
        stop = bound(D)
        for u in range(1, isqrt(max(0, 2 * stop - d*d)) + 1):
            if gcd(d, u) == 1:
                x = Fraction(u, d)
                if norm_part(x) <= stop:
                    yield x, D, norm_part(x)


def triples(m=M):
    """Return three poles and the product of the other odd norm parts."""
    ends = list(options(8*m//5, lambda D: 4*m*D//5))
    by_norm = defaultdict(list)
    for y, B, Q in options(4*m, lambda _: 8*m*m):
        by_norm[Q].append((y, B))
    for (x, A, P), (z, C, R) in combinations_with_replacement(ends, 2):
        n = m*A*C
        if P*R >= 2*n:
            continue
        for divisor in range(1, isqrt(n) + 1):
            if n % divisor:
                continue
            for Q in sorted({divisor, n//divisor}):
                for y, B in by_norm.get(Q, ()):
                    q, rem = divmod((n//Q)*B**2, P*R)
                    if rem == 0:
                        yield (x, y, z), q*A*C


@lru_cache(None)
def dyadic(n):
    """Ordered lists, leaving out the ordinary rotations of odd norm part one."""
    if n == 1:
        return [()]
    out = []
    d = 1
    while d*d < 2*n:
        for u in range(1, isqrt(2*n - d*d) + 1):
            if u != d and gcd(d, u) == 1:
                a = Fraction(u, d)
                P = norm_part(a)
                assert P > 1
                if n % P == 0:
                    out.extend((a, *tail) for tail in dyadic(n//P))
        d *= 2
    return out


def forward(s):
    budget, room = 1, Fraction(1)
    for a in s:
        D = odd(a.denominator)
        if a > room or budget % D:
            return False
        budget = budget//D * norm_part(a)
        room *= (1+a)/(1+a*a)
    return True


def data(s):
    value = prod(1+x*x for x in s)
    h = (value.denominator & -value.denominator).bit_length()
    h -= (value.numerator & -value.numerator).bit_length()
    assert value * Fraction(2)**h == M
    return h, h + sum(x.numerator % 3 != 0 for x in s)


def patterns():
    seen = set()
    for (u, v, w), n in triples():
        for word in dyadic(n):
            for i, j, k in combinations_with_replacement(range(1, len(word)), 3):
                s = (*word[:i], u, *word[i:j], v, *word[j:k], w, *word[k:])
                if s in seen or s[::-1] in seen:
                    continue
                seen.add(s)
                if forward(s) and forward(s[::-1]):
                    yield s


def compatible(s, p):
    """One connector must vanish. Retain only residues outside 0, ±1 up to sign."""
    singular = [i for i, x in enumerate(s) if norm_part(x) % p == 0]
    poles = [i for i, x in enumerate(s) if x.denominator % p == 0]

    def subword(start, stop):
        values = []
        for x in s[start:stop]:
            u = x.numerator * pow(x.denominator, -1, p) % p
            if min(u, p-u) > 1:
                values.append(min(u, p-u))
        return values

    for left, right in zip(singular, singular[1:]):
        inside = [i for i in poles if left < i < right]
        if len(inside) > 1:
            return True
        if inside:
            c, = inside
            if subword(left+1, c) == subword(c+1, right)[::-1]:
                return True
    return False


def generate():
    for s in patterns():
        ps = {p for x in s for p in primes(odd(x.denominator))}
        if data(s)[1] >= 8 and all(compatible(s, p) for p in ps):
            yield s


def label(s):
    return ' '.join(str(a) for a in s)


if __name__ == '__main__':
    print('triples', len(list(triples())))
    print('two directions', len(list(patterns())))
    for i, s in enumerate(generate()):
        print(i, *data(s), label(s))
