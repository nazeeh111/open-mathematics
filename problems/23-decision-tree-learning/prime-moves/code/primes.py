"""Recover all the minimal yes inputs of a monotone function.

A word is the integer mask of its high bits. No data or control labels
are supplied. The polynomial routine follows 'Forgetting tests in
monotone decision tree learning', Section 4 on exact recovery.
"""
from collections import Counter


def bits(word):
    while word:
        item = word & -word
        yield item
        word ^= item


def subsets(word):
    part = word
    while True:
        yield part
        if not part:
            return
        part = (part - 1) & word


def support(primes):
    names = 0
    for prime in primes:
        names |= prime
    return names


def minimal(primes):
    """Delete repetitions and strict supersets."""
    kept = []
    for p in sorted(set(primes), key=lambda x: (x.bit_count(), x)):
        if not any(q & p == q for q in kept):
            kept.append(p)
    return tuple(kept)


def restrict(primes, fixed, high):
    return minimal(p & ~fixed for p in primes if not p & (fixed ^ high))


def one(primes, word):
    return int(any(p & word == p for p in primes))


class Cones:
    """Each cache miss learns one new minimal yes or maximal no input."""

    def __init__(self, oracle, n, counts):
        self.raw = oracle
        self.all = (1 << n) - 1
        self.known = ([], [])
        self.counts = counts

    def ask(self, word):
        self.counts["queries"] += 1
        value = self.raw(word)
        if value not in (0, 1):
            raise ValueError("A Boolean membership query must return zero or one")
        return int(value)

    def __call__(self, word):
        self.counts["lookups"] += 1
        for value, mask in ((0, self.all ^ word), (1, word)):
            if any(p & mask == p for p in self.known[value]):
                return value
        value = self.ask(word)
        mask = word if value else self.all ^ word
        for i in bits(mask):
            if self.ask(word ^ i) == value:
                word ^= i
                mask ^= i
        self.known[value].append(mask)
        self.counts["cones"] += 1
        return value


def witness(poly):
    """A violating input for Booleanity, or None. Use x^A x^B = x^(A union B)."""
    delta = Counter()
    for p, x in poly.items():
        delta[p] -= x
        for q, y in poly.items():
            delta[p | q] += x * y
    return min((p for p, x in delta.items() if x),
               key=lambda p: (p.bit_count(), p), default=None)


def discrepancy(poly, shadow, ask, universe):
    bad = witness(poly)
    if bad is not None:
        return bad
    for bit in bits(support(poly)):
        bad = witness({p ^ bit: c for p, c in poly.items() if p & bit})
        if bad is not None:
            # A Boolean polynomial decreasing across this edge has values 1,0.
            return bad | bit if ask(bad) else bad
    for p in sorted(shadow):
        x = universe ^ p
        value = sum(c for t, c in poly.items() if not t & p)
        if value != ask(x):
            return x
    return None


def invert(ask, word):
    return sum((-1 if (word ^ x).bit_count() % 2 else 1) * ask(x)
               for x in subsets(word))


def recover(ask, n, d, counts, *, direct=True):
    """Return primes, or None on an overflow of the depth-d shadow bound.

    On a small cube, directly reading its values is cheaper. The bound on
    actual oracle queries still comes from the common cone cache.
    """
    if n < 0 or d < 0:
        raise ValueError("Negative input length or depth")
    d = min(n, d)
    full = (1 << n) - 1
    if ask(0):
        return (0,)
    if not ask(full):
        return ()
    if direct and n <= min(16, d + 3):
        counts["direct"] += 1
        return minimal(x for x in range(1, full + 1)
                       if ask(x) and all(not ask(x ^ i) for i in bits(x)))
    counts["polynomial"] += 1
    shadow = {0}
    poly = {}
    while True:
        x = discrepancy(poly, shadow, ask, full)
        if x is None:
            counts["shadow"] = len(shadow)
            return minimal(p for p in shadow
                           if ask(p) and all(not ask(p ^ i) for i in bits(p)))
        counts["extensions"] += 1
        group = 0
        while group in shadow:
            # Mixed difference of the current error. It is zero at the
            # empty exterior and nonzero at x. Keep this invariant.
            lo, hi = 0, x
            while (lo ^ hi).bit_count() > 1:
                changes = list(bits(lo ^ hi))
                mid = lo | sum(changes[:len(changes) // 2])
                value = sum((-1 if (group ^ t).bit_count() % 2 else 1) *
                            ask(mid | t) for t in subsets(group))
                value -= sum(c for p, c in poly.items()
                             if p & group == group and not p & ~(mid | group))
                if value:
                    hi = mid
                else:
                    lo = mid
            assert hi ^ lo
            group |= hi ^ lo
            x = lo
            if group.bit_count() > d:
                return None
        for t in subsets(group):
            if t not in shadow:
                shadow.add(t)
                if len(shadow) > 4 ** d:
                    return None
                c = invert(ask, t)
                if c:
                    poly[t] = c
