"""Size-preserving learner for the small-excess promise of Section 6.

Given s, epsilon, n and a total membership oracle, assume some s-leaf
tree for f has uniform mean at most 2+2^(1-t)+epsilon/2. Here 2^t is
the reduced denominator of Pr[f=1]. No such information is given to
the learner. Coordinates are indexed from the least significant bit.
"""
from fractions import Fraction
from functools import lru_cache
from math import ceil
from typing import Callable

from reduction import Branch, bits, scatter


def _draws(cells, radius):
    """Make the two-sided Hoeffding union bound at most 1/6."""
    # Ceil(log2(12*cells)) >= ln(12*cells). Use exact rational arithmetic.
    return ceil(Fraction((12*cells - 1).bit_length(), 2) / (radius * radius))


def _rank(query, n, budget, samples):
    """A common set of uniform base points can estimate all flip scores."""
    frequency = [0] * n
    for x in samples:
        y = query(x)
        for i in range(n):
            frequency[i] += y != query(x ^ (1 << i))
    # Dropping zero empirical scores preserves the maximizing sum.
    return tuple(sorted((i for i in range(n) if frequency[i]),
                        key=lambda i: -frequency[i])[:budget])


def _fit(order, ones, trials, cap):
    """Minimize the total number of errors on a uniformly weighted table.

    ones[u] counts positives out of trials measurements with retained
    assignment u. Values of the other bits are averaged out. Reusing a
    subtree in two locations always charges its leaves twice.
    """
    m = len(order)
    full = (1 << m) - 1

    @lru_cache(None)
    def count(free, x):
        if not free:
            return ones[x]
        j = free & -free
        return count(free ^ j, x) + count(free ^ j, x | j)

    @lru_cache(None)
    def best(free, x, size):
        pos = count(free, x)
        neg = (trials << free.bit_count()) - pos
        score = min(pos, neg)
        answer = int(neg < pos)
        if not score or size <= 1:
            return score, answer
        for j in bits(free):
            rest = free ^ (1 << j)
            child_cap = 1 << rest.bit_count()
            for left in range(max(1, size - child_cap), min(child_cap, size - 1) + 1):
                a, t0 = best(rest, x, left)
                if a >= score:
                    continue
                b, t1 = best(rest, x | (1 << j), size - left)
                if a + b < score:
                    score, answer = a + b, Branch(order[j], t0, t1)
                    if score == 0:
                        return score, answer
        return score, answer

    return best(full, 0, min(cap, 1 << m))


def learn(query: Callable[[int], int], n: int, s: int, eps: Fraction,
          getbits: Callable[[int], int]):
    """Return an ordinary tree, with confidence >= 2/3 on the promise.

    The random source getbits(k) supplies k fresh unbiased bits. When
    enumeration is cheaper than sampling, use exact uniform estimates.
    This is an asymptotic polynomial learner. Its finite constants,
    especially the 3^M search over restrictions, can be large.
    """
    if n < 0 or s < 1 or not 0 < eps <= 1:
        raise ValueError("invalid dimension, leaf bound or error")
    eps = Fraction(eps)
    if not n:
        return int(query(0))
    K = (ceil(32 / eps) - 1).bit_length()
    M = 2*K + 36
    total = _draws(n, eps / (16*M))
    cube = 1 << n
    if cube <= total:
        answers = tuple(int(query(x)) for x in range(cube))
        query = answers.__getitem__
        xs = range(cube)
    else:
        xs = (getbits(n) for _ in range(total))
    retained = _rank(query, n, M, xs)
    m = len(retained)
    missing = tuple(i for i in range(n) if i not in retained)
    needed = _draws(1 << m, eps / 8)
    completions = 1 << len(missing)
    trials = min(completions, needed)
    counts = []
    for u in range(1 << m):
        fixed = scatter(u, retained)
        if trials == completions:
            ys = range(completions)
        else:
            ys = (getbits(len(missing)) for _ in range(trials))
        counts.append(sum(query(fixed | scatter(y, missing)) for y in ys))
    return _fit(retained, counts, trials, min(s, M+1))[1]


def fixed_bias(query: Callable[[int], int], d: int, m: int, t: int, guards: int):
    """Encode a balanced d-bit oracle at bias m/2^t with a guarded branch.

    Continue on one at each new test. The trace counts an exact d-test
    lookup when using the original oracle, as for d-bit parity.
    """
    if d < 1 or t < 1 or m % 2 != 1 or not 0 < m < 1 << t or guards < 1:
        raise ValueError("expected an odd numerator, proper bias and positive dimensions")
    n = d + t - 1 + guards

    def target(x, *, trace=False):
        if not 0 <= x < 1 << n:
            raise ValueError("outside cube")
        for step in range(t-1):
            if not (x >> (d+step)) & 1:
                value = (m >> (t-1-step)) & 1
                return (value, step+1) if trace else value
        for j in range(guards):
            if not (x >> (d+t-1+j)) & 1:
                return (x & 1, t+j+1) if trace else (x & 1)
        label = query(x & ((1 << d)-1))
        return (label, n) if trace else label

    return n, target
