"""Independent optimal path budgets on small truth tables.

Unlike the learner, this check enumerates all subsets as candidate
modules, all admissible root tests and all choices of a preferred slot or set.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from recover import Unsupported, identify
from core import bits, require, support, subs
from structure import tables


def embed(x, slots):
    return sum(j for i, j in enumerate(slots) if x >> i & 1)


def section(t, mask, outside):
    slots = tuple(bits(mask))
    return sum(((t >> (outside | embed(x, slots))) & 1) << x
               for x in range(1 << len(slots)))


def narrow_table(n, t, k):
    maxsize = [0, 0]
    u = (1 << n)-1
    for x in range(1 << n):
        b = (t >> x) & 1
        z = x if b else x ^ u
        if all(((t >> (x ^ i)) & 1) != b for i in bits(z)):
            maxsize[b] = max(maxsize[b], z.bit_count())
    return min(maxsize) <= k


def pareto(profiles):
    return tuple(sorted(v for v in profiles
                        if not any(u != v and all(i <= j for i, j in zip(u, v))
                                   for u in profiles)))


def splice(v, i, a):
    return v[:i]+(a,)+v[i:]


@lru_cache(8192)
def marks(t, m):
    """Each section on the selected set must be constant or unary.
    Use its truth table directly, without comparing pairs of certificates.
    """
    found = []
    for mark in subs(m):
        if not mark:
            continue
        for outside in subs(m ^ mark):
            if (t >> outside) & 1 or not ((t >> (outside | mark)) & 1):
                continue
            which = sum(i for i in bits(mark) if (t >> (outside | i)) & 1)
            if which.bit_count() != 1 or (t >> (outside | (mark ^ which))) & 1:
                break
        else:
            found.append(mark)
    return tuple(found)


@lru_cache(150000)
def costs(n, t, d, k, multi=False):
    free = ((0,)*n,)
    if n <= d or t == 0 or t+1 == 1 << (1 << n):
        return free
    m = (1 << n)-1
    choices = set()
    for i in range(n):
        j = 1 << i
        z = m ^ j
        a, b = section(t, z, 0), section(t, z, j)
        if a == b:
            return tuple(splice(v, i, 0) for v in costs(n-1, a, d, k, multi))
        # A raw test is dominant if the two-bit swap is always allowed.
        if all(not ((t >> x) & 1) or (t >> ((x ^ p) | j)) & 1
               for x in subs(z) for p in bits(x)):
            low = costs(n-1, a, d, k, multi)
            high = costs(n-1, b, d, k, multi)
            for u, v in product(low, high):
                choices.add(splice(tuple(map(max, u, v)), i, 0))
            if free[0] in choices:
                return free
    if narrow_table(n, t, k):
        if multi:
            choices.update(tuple(int(not mark & i) for i in bits(m))
                           for mark in marks(t, m))
        else:
            choices.update(splice((1,)*(n-1), i, 0) for i in range(n))
    for g in range(1, m):
        r = g.bit_count()
        if r < 2:
            continue
        h = m ^ g
        # Compare all live sections exactly, independently of any seed terms.
        rows = [section(t, g, embed(x, tuple(bits(h)))) for x in range(1 << (n-r))]
        u = (1 << (1 << r))-1
        active = set(rows) - {0, u}
        if len(active) != 1:
            continue
        inner = next(iter(active))
        # Coordinates of the quotient are the exterior in order, then the slot.
        q = sum((row & 1) << i for i, row in enumerate(rows))
        q |= sum((row >> ((1 << r)-1)) << (i+(1 << (n-r))) for i, row in enumerate(rows))
        for a, b in product(costs(r, inner, d, k, multi), costs(n-r+1, q, d, k, multi)):
            merged = {j: price+b[-1] for j, price in zip(bits(g), a)}
            merged.update(zip(bits(h), b[:-1]))
            choices.add(tuple(merged[j] for j in bits(m)))
        if free[0] in choices:
            return free
    return pareto(choices)


def run(n, k):
    from recover import branching
    histogram, first = Counter(), {}
    for t in tables(n):
        shapes = costs(n, t, 2, k)
        try:
            g, _ = identify(n, 1 << n, lambda x: (t >> x) & 1, 2, k)
        except Unsupported:
            require(not shapes)
            histogram["outside"] += 1
            continue
        require(shapes)
        h = min(map(max, shapes)) if n else 0
        r = branching(g, 2)
        require(h <= r <= (k-1)*h)
        key = str((h, r))
        histogram[key] += 1
        first.setdefault(key, hex(t))
    return dict(n=n, k=k, pairs=histogram, examples=first)


if __name__ == "__main__":
    print(json.dumps([run(n, k) for k in (2, 3) for n in range(6)], indent=2, sort_keys=True))
