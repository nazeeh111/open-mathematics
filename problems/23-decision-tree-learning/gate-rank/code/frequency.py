"""Exact monotone fitting by ranks and intervals of conditional influence.

Only monotonicity is needed to trust a returned tree. The rank promise
is for producing a tree within the budget, not for recognizing a class.
Coordinates are singleton masks. Use Python 3.10 or later.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
from random import SystemRandom

from trees import Node, bits, demand


def price(r, j):
    """Pay one unit per answer and describe a subset within a prefix."""
    demand(1 <= j <= r, 'invalid prefix')
    return j + 1 + (comb(r, j)-1).bit_length()


def offers(order, budget):
    """Emit each affordable batch once in increasing order of price.

    An interval skips 'a' names before its first bit. A noninterval
    pays for its set within the smallest prefix containing it.
    """
    n = len(order)
    prev = list(range(min(n, budget)+1))
    for c in range(1, budget+1):
        for j in range(min(c, n), 0, -1):
            if j == c:
                yield c, order[:j]
                continue
            first_skip = 1 << (c-j-1)
            for a in range(first_skip, min(n-j+1, 2*first_skip)):
                yield c, order[a:a+j]
            if j == 1:
                continue
            r = prev[j]
            while r < n and price(r+1, j) <= c:
                r += 1
            for end in range(prev[j]+1, r+1):
                for first in combinations(range(end-1), j-1):
                    if first[0] < end-j:
                        yield c, tuple(order[i] for i in (*first, end-1))
            prev[j] = r


def simple(active, value):
    """Return a verified constant, disjunction or conjunction if possible."""
    if value(0):
        return 1
    if not value(active):
        return 0
    pos = sum(i for i in bits(active) if value(i))
    if not value(active ^ pos):
        t = 0
        for i in bits(pos):
            t = Node(i, t, 1)
        return t
    neg = sum(i for i in bits(active) if not value(active ^ i))
    if value(neg):
        t = 1
        for i in bits(neg):
            t = Node(i, 0, t)
        return t
    return None


def ranking(active, value, sample, random, stats):
    """Use all assignments when that costs less than the sample bound."""
    names = tuple(bits(active))
    count = Counter()
    if 1 << active.bit_count() <= sample:
        stats["exact"] += 1
        x = active
        while True:
            y = value(x)
            for i in bits(active ^ x):
                count[i] += y != value(x | i)
            if not x:
                break
            x = (x-1) & active
    else:
        stats["sampled"] += 1
        width = active.bit_length()
        for _ in range(sample):
            x = random.getrandbits(width) & active
            y = value(x)
            for i in names:
                count[i] += y != value(x ^ i)
    return tuple(sorted(names, key=lambda i: (-count[i], i)))


def assemble(chosen, children):
    """The first listed variable is the low bit of the branch index."""
    for i in chosen:
        children = [Node(i, a, b) for a, b in zip(children[::2], children[1::2])]
    demand(len(children) == 1, 'wrong number of continuations')
    return children[0]


def learn(n, budget, delta, ask, stats=None, *, rng=None, prefixes=False):
    """Return a fresh ordinary tree or None. No formula or ranking is supplied.

    The path budget pays j + ceil(log2(a+1)) for a length-j interval
    after skipping a bits. Other j-sets in the first r positions pay
    j + 1 + ceil(log2(binomial(r,j))). With prefixes=True use only
    intervals starting at the top.
    In the randomized branch each probability guarantee assumes fresh
    independent unbiased bits. An injected RNG supports reproducible tests.
    """
    margin = Fraction(delta)
    demand(n >= 0 and budget >= 0 and 0 < margin <= 1, 'input parameters')
    random = SystemRandom() if rng is None else rng
    count = Counter()
    # There are at most 8^budget calls. ln(6 n 8^budget) <= bitlength(6 n)+3B.
    log_bound = (6*max(1, n)).bit_length() + 3*budget
    amount = 9*log_bound*margin.denominator**2
    divisor = 2*margin.numerator**2
    sample = (amount+divisor-1)//divisor

    @cache
    def query(x):
        y = ask(x)
        demand(y in (0, 1), 'non-Boolean answer')
        return int(y)

    # Explicit stack of generators. Even a large input need not fit the
    # interpreter's recursion limit. Unsuccessful branches are discarded.
    def search(active, ones, room):
        count["calls"] += 1

        def value(x):
            return query(x | ones)

        direct = simple(active, value)
        if direct is not None or room == 0:
            return direct
        order = ranking(active, value, sample, random, count)
        choices = ((j, order[:j]) for j in range(1, min(len(order), room)+1))
        for charge, chosen in (choices if prefixes else offers(order, room)):
            count["choices"] += 1
            children = []
            left = active ^ sum(chosen)
            for w in range(1 << len(chosen)):
                added = sum(i for p, i in enumerate(chosen) if w >> p & 1)
                child = yield left, ones | added, room-charge
                if child is None:
                    break
                children.append(child)
            else:
                count["batches"] += 1
                return assemble(chosen, children)
        return None

    frames = [search((1 << n)-1, 0, budget)]
    answer = None
    while frames:
        try:
            child_spec = frames[-1].send(answer)
            frames.append(search(*child_spec))
            answer = None
        except StopIteration as done:
            frames.pop()
            answer = done.value
    count["queries"] = query.cache_info().misses
    count["sample_bound"] = sample
    if stats is not None:
        stats.update(count)
    return answer
