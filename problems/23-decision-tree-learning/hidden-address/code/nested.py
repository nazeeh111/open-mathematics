"""Recover a decision tree for nested addresses with a bounded cost.

Words and tests use integer masks, bit zero first. Returned trees are
ordinary trees of (one-bit mask, low, high) triples and Boolean leaves.
The field construction is for the asymptotic guarantee. Its cost can
be prohibitive even at modest budgets.
"""
from functools import lru_cache
from repair_learner import bits, subsets, repair_pools, try_table


def remainder(x, mod):
    """Binary polynomial remainder, monomials in increasing bit positions."""
    while x.bit_length() >= mod.bit_length():
        x ^= mod << (x.bit_length() - mod.bit_length())
    return x


def modulus(m):
    for p in range((1 << m) | 1, 2 << m, 2):
        if all(remainder(p, q) for q in range(2, 1 << (m//2+1))):
            return p
    raise ArithmeticError("No irreducible modulus")


def mult(x, y, mod):
    product = 0
    while y:
        if y & 1:
            product ^= x
        x <<= 1
        y >>= 1
    return remainder(product, mod)


def power_words(n, strength):
    """A binary universal family of the requested strength."""
    m = max(1, n.bit_length() + strength)
    mod = modulus(m)
    for a in range(1 << m):
        columns = []
        u = 1
        for _ in range(n):
            columns.append(u)
            u = mult(u, a, mod)
        for b in range(1 << m):
            yield sum(((b & p).bit_count() % 2) << j for j, p in enumerate(columns))


def probes(n, d):
    # This shortcut costs at most 4*2^(8d) times a polynomial in n.
    if n <= 8*d + 2*n.bit_length():
        yield from range(1 << n)
    else:
        yield from power_words(n, 4*d)


def components(positions, graph):
    remaining = positions
    while remaining:
        pending = remaining & -remaining
        component = 0
        while pending:
            i = pending & -pending
            remaining ^= i
            component |= i
            pending = (pending | graph[i]) & remaining
        yield component


def find_split(free, ask, words):
    """Return relevant bits and one disjoint factor, using both graphs."""
    relevant = 0
    for i in bits(free):
        if any(ask(x & ~i) != ask(x | i) for x in words):
            relevant |= i
    # The conjunction graph joins pairs exhibiting an OR, and conversely.
    for conjunction in (True, False):
        graph = {i: 0 for i in bits(relevant)}
        for i in bits(relevant):
            for j in bits(relevant & (i-1)):
                for x in words:
                    z = x & ~(i | j)
                    if (ask(z | i) == ask(z | j) == conjunction
                            and not ask(z) and ask(z | i | j)):
                        graph[i] |= j
                        graph[j] |= i
                        break
        part = next(components(relevant, graph), relevant)
        if part != relevant:
            return relevant, part, conjunction
    return relevant, None, None


def graft(first, second, passing):
    if type(first) is bool:
        if first == passing:
            return copy_tree(second)
        return first
    i, l, r = first
    return (i, graft(l, second, passing), graft(r, second, passing))


def copy_tree(t):
    if type(t) is bool:
        return t
    i, l, r = t
    return (i, copy_tree(l), copy_tree(r))


def certified(tree, ask, free, depth, ones=0):
    if tree is None or depth < 0:
        return False
    if type(tree) is bool:
        return tree == ask(ones) == ask(ones | free)
    i, l, r = tree
    return (i.bit_count() == 1 and bool(i & free)
            and certified(l, ask, free ^ i, depth-1, ones)
            and certified(r, ask, free ^ i, depth-1, ones | i))


def nested(n, d, oracle, stats=None):
    """Return an exact tree, or None on failure of the cost-d search."""
    if min(n, d) < 0:
        raise ValueError("Negative dimension or budget")
    if stats is None:
        stats = {}
    stats.update(calls=0, products=0, choices=0, queries=0, discarded=0)

    @lru_cache(None)
    def value(z):
        stats["queries"] += 1
        return bool(oracle(z))

    def solve(free, base, budget):
        stats["calls"] += 1

        def ask(y):
            return value(base | (y & free))

        def accepts(t):
            return certified(t, ask, free, budget)

        if ask(0) == ask(free):
            return ask(0)
        if budget == 0:
            return None
        # Re-index free coordinates to avoid sampling fixed bits.
        coords = list(bits(free))
        if len(coords) <= budget:
            return try_table(ask, free, budget)
        if len(coords) <= 8*budget + 2*len(coords).bit_length():
            # This is the full-table shortcut of probes(), with no re-indexing.
            words = range(free+1) if free == (1 << len(coords))-1 else tuple(subsets(free))
        else:
            words = tuple(sum(coords[j] for j in range(len(coords)) if x >> j & 1)
                          for x in probes(len(coords), budget))
        active, a, conjunction = find_split(free, ask, words)
        if active.bit_count() <= budget:
            trial = try_table(ask, active, budget)
            return trial if accepts(trial) else None
        if a is not None:
            stats["products"] += 1
            b = active ^ a
            for cost in range(1, budget):
                x = solve(a, base | (b if conjunction else 0), cost)
                if x is not None:
                    y = solve(b, base | (a if conjunction else 0), budget-cost)
                    if y is not None:
                        trial = graft(x, y, conjunction)
                        if accepts(trial):
                            return trial
                stats["discarded"] += 1
            return None
        if not ask(active):
            return None
        for pool in repair_pools(ask, active)[0]:
            stats["choices"] += 1
            i = pool & -pool
            lo = solve(active ^ i, base, budget-1)
            if lo is not None:
                hi = solve(active ^ i, base | i, budget-1)
                if hi is not None:
                    trial = i, lo, hi
                    if accepts(trial):
                        return trial
            stats["discarded"] += 1
        return None

    try:
        return solve((1 << n)-1, 0, min(n, d))
    finally:
        value.cache_clear()
