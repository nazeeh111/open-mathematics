"""Learn an increasing rule with hidden control bits.

Words use bit 0 first. A leaf is a bool, a test is a triple
(one-bit mask, zero subtree, one subtree). Every copy is counted.
The caller provides the two budgets, without any positions or gates.
"""
from functools import lru_cache


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def minimize(ask, mask):
    if not ask(mask):
        raise ValueError("Expected a positive set")
    for i in bits(mask):
        if ask(mask ^ i):
            mask ^= i
    return mask


def repair_pools(ask, active, p=None):
    """Return the candidate pools for each maximal-scoring recorded repair."""
    if p is None:
        p = minimize(ask, active)
    if not p or not ask(p) or any(ask(p ^ i) for i in bits(p)):
        raise ValueError("Expected a nonempty minimal positive set")
    records = {}
    for i in bits(p):
        def works(x):
            return ask((p ^ i) | x)
        remaining = active ^ p
        while works(remaining):
            x = minimize(works, remaining)
            if not x:
                raise ValueError("An empty repair would contradict minimality")
            records[x] = 0
            remaining ^= x
    for x in records:
        for i in bits(p):
            word = (p ^ i) | x
            if ask(word) and all(not ask(word ^ j) for j in bits(x)):
                records[x] |= i
    if not records:
        return [(p,)]
    best = max(v.bit_count() for v in records.values())
    # K is a subset of P. Use the repair X only when K equals P.
    return [(k, (p ^ k) or x)
            for x, k in records.items() if k.bit_count() == best]


def try_table(ask, active, limit):
    relevant = 0
    while relevant.bit_count() <= limit:
        exterior = active ^ relevant
        for word in subsets(relevant):
            if ask(word) != ask(word | exterior):
                for i in bits(exterior):
                    word |= i
                    if ask(word):
                        relevant |= i
                        break
                else:
                    raise ValueError("Expected an increasing oracle")
                break
        else:
            def expand(free, ones):
                if not free:
                    return bool(ask(ones))
                i = free & -free
                return (i, expand(free ^ i, ones), expand(free ^ i, ones | i))
            return expand(relevant, 0)
    return None


def learn(n, k, w, oracle, stats=None):
    """Return the exact tree, or None if the bounded search fails."""
    if min(n, k, w) < 0:
        raise ValueError("Negative dimension or budget")
    if stats is None:
        stats = {}
    stats.update(calls=0, trials=0, queries=0, discarded=0)

    @lru_cache(None)
    def value(x):
        stats['queries'] += 1
        return oracle(x)

    def solve(active, ones, b):
        stats['calls'] += 1

        def ask(x):
            return value(x | ones)

        table = try_table(ask, active, b + w)
        if table is not None or b == 0:
            return table
        for pool in repair_pools(ask, active)[0]:
            stats['trials'] += 1
            i = pool & -pool
            lo = solve(active ^ i, ones, b - 1)
            if lo is not None:
                hi = solve(active ^ i, ones | i, b - 1)
                if hi is not None:
                    return i, lo, hi
            stats['discarded'] += 1
        return None

    try:
        return solve((1 << n) - 1, 0, min(n, k))
    finally:
        value.cache_clear()


def evaluate(tree, word):
    while type(tree) is not bool:
        i, lo, hi = tree
        tree = hi if word & i else lo
    return tree
