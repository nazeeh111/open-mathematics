"""Cyclic frequency classes with the necessary congruence counts."""

from itertools import combinations
from math import gcd


def balanced(m, positive):
    n = 2 * m - 1
    s = set(positive)
    s.update((-j) % n for j in positive)
    if len(s) != m:
        return False
    for d in range(2, n):
        if n % d:
            continue
        counts = [0] * d
        for j in s:
            counts[j % d] += 1
        if max(counts) - min(counts) > 1:
            return False
    return True


def supports(m):
    n = 2 * m - 1
    units = [a for a in range(1, m) if gcd(a, n) == 1]
    tail = (0,) * (m % 2)
    seen = set()
    for seq in combinations(range(1, m), m // 2):
        p = tail + seq
        if seq in seen:
            continue
        for a in units:
            seen.add(tuple(sorted(min(a * j % n, (-a * j) % n) for j in seq)))
        if balanced(m, p):
            yield p
