"""Select restrictions before collecting joint-query scores.

The sampler affects which descriptions are found. Validation and the final
loss use independent fair input bits regardless of the choice of sampler.
The automatic trial chooses the biases from memberships alone and can fail.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import ceil, prod
from random import Random, SystemRandom

from residual import explore, finish, forced_leaves
from shadow import subsets
from trees import bits, demand, ceil_log


def generator(seed):
    return SystemRandom() if seed is None else Random(seed)


def table_score(mask, ask, rows, total):
    """Each row has a free set and a uniform completion, with multiplicity."""
    if not mask:
        return Fraction(1)
    words = Counter()
    for (free, x), mult in rows.items():
        if mask & ~free == 0:
            words[x & ~mask] += mult
    if not words:
        return Fraction(0)
    order = tuple(reversed(list(subsets(mask))))
    tables = Counter()
    for z, mult in words.items():
        tables[tuple(ask(z | u) for u in order)] += mult
    charge = sum(mult*forced_leaves(labels) for labels, mult in tables.items())
    return Fraction(charge, total*len(order))


def batch_size(n, tau):
    # A single batch covers every prospective set by Hoeffding and a union bound.
    return ceil(8*(n+4)/tau**2)


def sample_faces(n, draw, rng, count):
    """draw(rng) must return (fixed mask, ones among the fixed bits)."""
    full = (1 << n)-1
    rows = Counter()
    for _ in range(count):
        m, o = draw(rng)
        demand(0 <= m <= full and 0 <= o and not o & ~m, 'invalid face')
        rows[full ^ m, (rng.getrandbits(n) & ~m) | o] += 1
    return rows


class Product:
    """Independent dyadic probabilities of ones in the completed word.

    For probability p the face leaves the bit free with probability
    2 min(p,1-p) and otherwise fixes it to the more likely bit.
    """
    def __init__(self, biases):
        self.biases = tuple(map(Fraction, biases))
        self.coins = {}
        self.scale = {}
        for j, p in enumerate(self.biases):
            d = p.denominator
            demand(0 <= p <= 1 and d & (d-1) == 0, 'use dyadic probabilities')
            self.coins[1 << j] = p.numerator, d.bit_length()-1
            self.scale[1 << j] = 2*min(p, 1-p)

    def draw(self, rng):
        m = o = 0
        for i, (a, k) in self.coins.items():
            d = 1 << k
            if rng.getrandbits(k) >= 2*min(a, d-a):
                m |= i
                if 2*a > d:
                    o |= i
        return m, o

    def centers(self, rng, count):
        # Integrate the event "S free" exactly. All remaining bits are
        # independent even under this conditioning, so keep just the center.
        n = len(self.biases)
        full = (1 << n)-1
        if 1 << n <= count:
            weights = {(full, 0): 1}
            for i, (a, k) in self.coins.items():
                weights = {(full, x | b): old*w for (_, x), old in weights.items()
                           for b, w in [(0, (1 << k)-a), (i, a)] if w}
            return weights, sum(weights.values()), True
        words = Counter()
        for _ in range(count):
            x = sum(i for i, (a, k) in self.coins.items() if rng.getrandbits(k) < a)
            words[full, x] += 1
        return words, count, False

    def factor(self, mask):
        return prod((self.scale[i] for i in bits(mask)), start=Fraction(1))


def collect(n, size, tau, ask, sampler, *, rng=None, stats=None):
    """sampler is a Product or a callable taking a fresh random generator."""
    tau = Fraction(tau)
    demand(n >= 0 and size >= 1 and 0 < tau <= 1, 'invalid collection parameters')
    if rng is None:
        rng = generator(None)
    limit = batch_size(n, tau)
    if isinstance(sampler, Product):
        demand(len(sampler.biases) == n, 'product dimension')
        rows, total, exact = sampler.centers(rng, limit)
        factor = sampler.factor
    else:
        rows, total, exact = sample_faces(n, sampler, rng, limit), limit, False
        factor = lambda _: Fraction(1)
    if stats is not None:
        stats.update(exact=exact, centers=len(rows))

    def score(m):
        scale = factor(m)
        if scale < 3*tau/4:
            return Fraction(0)
        return scale*table_score(m, ask, rows, total)
    return explore(n, size, tau, score, len(rows) if exact else limit, stats)


def discover(n, ask, rng, stats=None):
    """Bias coordinates in short minimal positive certificates toward one."""
    limit = ceil_log(4*max(n, 1))
    samples = 32*max(n, 1)*ceil_log(12*max(n, 1))
    pool = width = 0
    for _ in range(samples):
        x = rng.getrandbits(n)
        if not x & ~pool or not ask(x) or ask(x & pool):
            continue
        for i in bits(x):
            if ask(x ^ i):
                x ^= i
        d = x.bit_count()
        if d <= limit:
            width = max(width, d)
            pool |= x
    W = 1 << ceil_log(max(2, width))
    if stats is not None:
        stats.update(samples=samples, preferred=pool, scale=W)
    return Product(Fraction(W-1, W) if pool & i else Fraction(1, 2)
                   for i in bits((1 << n)-1))


def learn(n, size, epsilon, ask, *, sampler=None, tau=None, count=1, seed=None, stats=None):
    """Automatic polynomial-time trial, or use the given sampler and budget.

    The default collection threshold is size^(-2). A successful return meets
    the error and leaf bounds. The structural hypothesis is needed to rule
    out failure. An explicit seed selects a repeatable diagnostic run.
    """
    eps = Fraction(epsilon)
    if tau is None:
        tau = Fraction(1, size**2) if size >= 1 else 1
    demand(n >= 0 and size >= 1 and 0 < eps < 1 and count >= 1, 'invalid parameters')
    query = cache(ask)
    rng = generator(seed)
    if sampler is None:
        sampler = discover(n, query, rng, stats)
    pool = collect(n, size, tau, query, sampler, rng=rng, stats=stats)
    return finish(n, size, eps, query, pool, count, stats)
