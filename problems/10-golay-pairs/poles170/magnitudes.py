"""Enumerate exceptional magnitudes using the two outside parts of the list.

Positions with odd denominator part greater than one are called nondyadic.
Here m is the odd part of the length and k their prescribed number.
"""
from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from math import gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "threepoles"))
from arithmetic import compatible, data, dyadic, forward, label, odd, options, primes

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

M = 85


@cache
def divisors(n):
    assert n > 0 and n % 2 == 1
    out = [1]
    for p in primes(n):
        old = out[:]
        q = 1
        while n % p == 0:
            n //= p
            q *= p
            out.extend(x*q for x in old)
    assert n == 1
    return sorted(out)


@cache
def dyadics(limit):
    """All lists of dyadic exceptions with odd norm product at most limit."""
    return [(j, s) for j in range(1, limit+1, 2) for s in dyadic(j)]


def arms(k):
    bound = 2**(k-1)*M//5
    for x, A, P in options(2*bound, lambda a: bound*a):
        for T, word in dyadics(bound*A*A//P):
            if T % A:
                continue
            v = T*P//A
            for j in range(1, len(word)+1):
                s = (*word[:j], x, *word[j:])
                if forward(s):
                    for B in divisors(v)[1:]:
                        yield v, A, B, s


@lru_cache(maxsize=32768)
def inverse_norm(B, Q):
    """Find all positive reduced x with prescribed odd denominator and norm parts."""
    out = []
    for t in (Q, 2*Q):
        d = B
        while d*d < t:
            u = isqrt(t-d*d)
            if u*u+d*d == t and gcd(u, d) == 1:
                out.append(Fraction(u, d))
            d *= 2
    return out


def joins(k, counts):
    parts = sorted(arms(k), key=lambda r: Fraction(r[0], r[1]))
    counts["arms"] = len(parts)
    for i, left in enumerate(parts):
        v, A, B, _ = left
        for j in range(i+1):
            right = parts[j]
            w, D, C, _ = right
            if v*w >= 2**(k-2)*M*A*D:
                break
            counts["joins"] += 1
            yield (left, right) if B <= C else (right, left)


def four(left, right):
    v, A, B, s = left
    w, D, C, t = right
    n, rem = divmod(M*A*D*(B*C)**2, v*w)
    if rem:
        return
    for Q in divisors(n):
        if 2*Q <= B*B or 2*n <= Q*C*C or gcd(B, Q) > 1:
            continue
        for y in inverse_norm(B, Q):
            for R in divisors(n//Q):
                if 2*R <= C*C or gcd(C, R) > 1:
                    continue
                for z in inverse_norm(C, R):
                    for middle in dyadic(n//Q//R):
                        yield (*s, y, *middle, z, *t[::-1])


def select(k, join):
    count = Counter()
    seen = set()
    out = []
    for left, right in joins(k, count):
        for term in join(left, right):
            if term in seen or term[::-1] in seen:
                continue
            seen.add(term)
            count["lists"] += 1
            if not (forward(term) and forward(term[::-1])):
                continue
            count["two directions"] += 1
            if data(term)[1] < 8:
                continue
            count["modulo three"] += 1
            ps = {p for x in term for p in primes(odd(x.denominator))}
            if all(compatible(term, p) for p in ps):
                out.append(min(term, term[::-1]))
    assert len(out) == len(set(out))
    return count, sorted(out)


def report(k, join):
    count, kept = select(k, join)
    for key in ("arms", "joins", "lists", "two directions", "modulo three"):
        print(key, count[key])
    print("residues", len(kept))
    for i, s in enumerate(kept):
        print(i, *data(s), label(s))


if __name__ == "__main__":
    report(4, four)
