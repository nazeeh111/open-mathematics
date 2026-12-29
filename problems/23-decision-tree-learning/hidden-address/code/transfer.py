"""Deterministic composition with a sound, time-bounded exact learner.

Call transfer(n, k, s, oracle, terminal). The terminal callback has
arguments (positions, query, s). Positions and query words are bit masks.
The callback returns an exact tree or None, and must enforce its own time
bound. A returned tree may repeat tests. Leaves are booleans and a test
is a triple (one-bit mask, low, high). The underlying target is increasing.
"""
from functools import lru_cache
from itertools import product
from nested import certified, graft
from repair_learner import bits, subsets, repair_pools, minimize


def fresh(tree, free, ones=0):
    """Remove redundant tests before reading sets of accepting literals."""
    if type(tree) is bool:
        return tree
    i, l, h = tree
    if i.bit_count() != 1:
        raise ValueError("bad test")
    if not (i & free):
        return fresh(h if i & ones else l, free, ones)
    return (i, fresh(l, free ^ i, ones), fresh(h, free ^ i, ones | i))


def dual(tree):
    if type(tree) is bool:
        return not tree
    i, l, h = tree
    return i, dual(h), dual(l)


def primes(tree):
    def leaves(t, ones):
        if type(t) is bool:
            if t:
                yield ones
        else:
            i, l, h = t
            yield from leaves(l, ones)
            yield from leaves(h, ones | i)

    rows = set(leaves(tree, 0))
    return sorted(x for x in rows if not any(y != x and (x & y) == y for y in rows))


def cheapest(B, label):
    """Minimum number of yes leaves for an increasing truth table."""
    @lru_cache(None)
    def dp(room, on):
        if label(on):
            return 1, True
        if not label(on | room):
            return 0, False
        best = None
        for i in bits(room):
            a, left = dp(room ^ i, on)
            b, right = dp(room ^ i, on | i)
            if best is None or a+b < best[0]:
                best = (a+b, (i, left, right))
        return best

    def write(t):
        if type(t) is bool:
            return t
        i, l, r = t
        return i, write(l), write(r)

    try:
        return write(dp(B, 0)[1])
    finally:
        dp.cache_clear()


def attach(free, ask, b, s, terminal, passing, counts):
    """One orientation. Normalize OR to AND inside the product test."""
    def yes(word):
        return ask(word if passing else free ^ word) == passing

    parts = list(bits(free))
    while True:
        small = [B for B in parts if B.bit_count() <= b]
        union = sum(small)
        rest = free ^ union
        factors = []
        for B in small:
            t = cheapest(B, lambda z: yes(z | (free ^ B)))
            if t is False:
                return None
            factors.append(t)
        counts["terminal"] += 1

        def query(z):
            return ask((z & rest) | (union if passing else 0))

        last = terminal(rest, query, s)
        if last is None:
            return None
        last = fresh(last, rest)
        if not certified(last, query, rest, rest.bit_count()):
            return None
        if not passing:
            last = dual(last)
        factors.append(last)

        # Test small projections and the last factor at once. Their
        # inputs are disjoint, and at most s tuples can pass.
        for ordinal, rows in enumerate(product(*(primes(t) for t in factors))):
            z = sum(rows)
            if yes(z):
                if ordinal >= s:
                    return None
                continue
            zeros = minimize(lambda x: not yes(free ^ x), free ^ z)
            touched = [B for B in parts if B & zeros]
            if len(touched) < 2:
                raise RuntimeError("A failed product must cross two blocks")
            parts = [B for B in parts if not B & zeros] + [sum(touched)]
            counts["merges"] += 1
            break
        else:
            answer = True
            for t in factors:
                answer = graft(answer, t, True)
            return answer if passing else dual(answer)


def transfer(n, k, s, oracle, terminal, stats=None):
    if min(n, k) < 0 or s < 1:
        raise ValueError("Invalid parameters")
    if stats is None:
        stats = {}
    stats.update(calls=0, trials=0, merges=0, terminal=0, queries=0)

    @lru_cache(None)
    def value(word):
        stats["queries"] += 1
        return bool(oracle(word))

    def solve(free, base, b):
        stats["calls"] += 1

        def ask(z):
            return value(base | (z & free))

        if ask(0) == ask(free):
            return ask(0)
        for passing in (True, False):
            result = attach(free, ask, b, s, terminal, passing, stats)
            if result is not None and certified(result, ask, free, free.bit_count()):
                return result
        if b:
            for pool in repair_pools(ask, free)[0]:
                stats["trials"] += 1
                i = pool & -pool
                l = solve(free ^ i, base, b-1)
                if l is not None:
                    r = solve(free ^ i, base | i, b-1)
                    if r is not None:
                        return i, l, r
        return None

    try:
        return solve((1 << n)-1, 0, min(n, k))
    finally:
        value.cache_clear()
