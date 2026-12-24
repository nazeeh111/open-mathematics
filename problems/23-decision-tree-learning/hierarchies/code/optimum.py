"""Independent truth-table optima. All next raw coordinates compete.

A table packs its value at assignment x into bit x of an integer.
Optima for the two directions use distinct decision trees if necessary.
"""
from functools import lru_cache
from typing import NamedTuple
from core import bits, require, subs


class Cost(NamedTuple):
    leaves: int
    rank: int
    v: int
    u0: int
    u1: int


def full(n):
    return (1 << (1 << n))-1


def truth(n, f):
    return sum(1 << x for x in range(1 << n) if f(x))


@lru_cache(None)
def masks(n, i):
    """Merge the groups of positions differing in input bit i."""
    m = []
    k = i
    while k < (1 << n):
        m.append(full(n)//((1 << k)+1))
        k *= 2
    return m


def split(n, t, i):
    ms = masks(n, i)
    a, b = t & ms[0], (t >> i) & ms[0]
    for j, m in enumerate(ms[1:]):
        k = i << j
        a = (a | (a >> k)) & m
        b = (b | (b >> k)) & m
    return a, b


def join(a, b):
    return max(a, b)+int(a == b)


@lru_cache(400000)
def optimum(n, t):
    if t == 0 or t == full(n):
        return Cost(1, 0, 0, int(not t), int(bool(t)))
    leaves = v = u0 = u1 = 1 << n
    rank = n
    for i in bits((1 << n)-1):
        a, b = split(n, t, i)
        if a == b:
            return optimum(n-1, a)
        x, y = optimum(n-1, a), optimum(n-1, b)
        leaves = min(leaves, x.leaves+y.leaves)
        rank = min(rank, join(x.rank, y.rank))
        v = min(v, max(1, x.v+y.v))
        u0, u1 = min(u0, x.u0+y.u0), min(u1, x.u1+y.u1)
    return Cost(leaves, rank, v, min(2*v, u0), min(2*v, u1))


def cube(n, values):
    """Does a nonempty set fill the subcube spanned by its words?"""
    values = tuple(values)
    hi, lo = 0, (1 << n)-1
    for y in values:
        hi |= y
        lo &= y
    return bool(values) and len(values) == 1 << (hi ^ lo).bit_count()


def crosscheck(n, t, opt):
    full_set = (1 << n)-1
    for i in bits(full_set):
        actual = split(n, t, i)
        for a in (0, 1):
            for x in range(1 << (n-1)):
                word = (x & (i-1)) | ((x & ~(i-1)) << 1) | a*i
                require(((actual[a] >> x) ^ (t >> word)) & 1 == 0)
    if opt.v:
        require((opt.v == 1) == (opt.rank == 1))
        require(2*opt.v <= opt.leaves and (1 << (opt.rank-1)) <= opt.v)
        for b, u in enumerate(opt[3:]):
            require(opt.v <= u <= 2*opt.v)
            values = [x for x in subs(full_set) if (t >> x) & 1 == b]
            require((u == 1) == cube(n, values))


def embed(mask, word):
    """Insert word in the positions selected by mask."""
    return sum(i for j, i in enumerate(bits(mask)) if word & (1 << j))


def atomic_first(n, f, block):
    """Optimal rank if we finish reading block's function before switching.

    The suffix of the computation can interleave other blocks arbitrarily.
    The table of f is independently inspected to determine suffix costs.
    """
    mask, h = block
    rest = ((1 << n)-1) ^ mask
    d = rest.bit_count()
    costs = {}
    for x in subs(mask):
        t = truth(d, lambda y: f(x | embed(rest, y)))
        require(costs.setdefault(h(x), t) == t)
    require(len(costs) == 2)
    suffix = {b: optimum(d, t).rank for b, t in costs.items()}

    @lru_cache(None)
    def best(m, a):
        possible = {h(a | x) for x in subs(m)}
        if len(possible) == 1:
            return suffix[possible.pop()]
        return min(join(best(m ^ j, a), best(m ^ j, a | j)) for j in bits(m))

    return best(mask, 0)
