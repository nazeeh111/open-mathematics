"""Select universal tests over F_2 and check the implication by exhaustive replay."""

from functools import lru_cache
from itertools import combinations

from cases import matchings, require


def chain(n):
    return [(1 << n) - (1 << k) for k in range(n + 1)]


def square_order(n, words):
    known = set(chain(n))
    pending = set(words) - known
    require(known <= set(words), "missing anchors")
    while pending:
        before = len(pending)
        for x in sorted(pending):
            if allowed(n, x, known):
                yield x
                known.add(x)
                pending.remove(x)
        require(len(pending) < before, "missing square")


def allowed(n, x, known):
    for i in range(n):
        a = x ^ (1 << i)
        if x >> i & 1 and a in known:
            for j in range(n):
                if not x >> j & 1 and x | (1 << j) in known and a | (1 << j) in known:
                    return True
    return False


def row_selected(n, words, h):
    """Yield the ordered nonsorted words and whether they enter the parity basis."""
    degree = 1 << (h - 2)
    anchors = chain(n)
    coords = {
        sum(1 << i for i in part): 0
        for r in range(1, min(degree, n) + 1)
        for part in combinations(range(n), r)
    }
    for j, s in enumerate(coords):
        coords[s] = j

    @lru_cache(maxsize=2048)
    def row(x):
        bits = 0
        if x.bit_count() <= degree and (1 << x.bit_count()) < len(coords):
            m = x
            while m:
                bits |= 1 << coords[m]
                m = (m - 1) & x
            return bits
        for m, a in coords.items():
            if x & m == m:
                bits |= 1 << a
        return bits

    span = [{}, {}]
    for x in square_order(n, words):
        k = n - x.bit_count()
        v = row(x) ^ row(anchors[k])
        basis = span[k % 2]
        accepted = False
        while v:
            j = v.bit_length()
            if j not in basis:
                basis[j] = v
                accepted = True
                break
            v ^= basis[j]
        yield x, accepted
    row.cache_clear()


def verify_case(n, h, test, accepted):
    # Each bit here names a set of words sorted by a complete ending.
    every = some = accepted[0]
    used = drop = 0
    limit = 3 * n // 2
    for x, include in row_selected(n, test, h):
        every &= accepted[x]
        if include:
            some &= accepted[x]
            used += 1
            if h == 2 and used >= limit:
                require(not some, "rank at successful prefix")
        else:
            drop += 1
        require(every == some, "unsound omission")
    return (int(bool(some)), used, drop)


def census(n, last):
    actions = []
    for row in matchings(tuple(range(n))):
        move = []
        for x in range(1 << n):
            y = x
            for i, j in row:
                if x >> i & 1 and not x >> j & 1:
                    y ^= (1 << i) | (1 << j)
            move.append(y)
        actions.append(move)
    tests = {tuple(sorted({b[x] for x in a})) for a in actions for b in actions}
    sets = {sum(1 << y for y in chain(n))}
    for h in range(1, last + 1):
        sets = {
            sum(1 << x for x, y in enumerate(a) if s >> y & 1)
            for s in sets
            for a in actions
        }
        if h < 2:
            continue
        accepted = [0] * (1 << n)
        for j, s in enumerate(sorted(sets)):
            while s:
                least = s & -s
                accepted[least.bit_length() - 1] |= 1 << j
                s -= least
        totals = [verify_case(n, h, test, accepted) for test in sorted(tests)]
        yield [
            n,
            h,
            len(actions) ** h,
            len(sets),
            len(tests),
            sum(x[0] for x in totals),
            sum(x[2] for x in totals),
            sum(x[0] * x[2] for x in totals),
        ]


def experiment():
    for n, h in ((3, 4), (4, 4), (5, 3), (6, 3)):
        yield from census(n, h)


if __name__ == "__main__":
    for row in experiment():
        print(*row, flush=True)
