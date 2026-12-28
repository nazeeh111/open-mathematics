"""Check two layers on arbitrary binary inputs, allowing arbitrary pairs and idles.

Bit i of an integer is the input bit on wire i, counting from zero. No prefix
or normal form is needed. A negative answer comes from the exhaustive search.
"""
from collections import Counter, defaultdict


def require(condition, message):
    if not condition:
        raise ValueError(message)


def goal(n, x):
    return (1 << n) - (1 << (n - x.bit_count()))


def simulate(x, rows):
    for row in rows:
        for i, j in row:
            if x >> i & 1 and not x >> j & 1:
                x ^= (1 << i) | (1 << j)
    return x


def legal(n, rows):
    for row in rows:
        require(all(0 <= i < j < n for i, j in row), "bad comparator")
        require(len({i for e in row for i in e}) == 2 * len(row), "overlap")


def solve(n, words):
    """Return a pair of layers sorting every word in the set, or None."""
    words = sorted(set(words))
    require(n >= 1 and all(0 <= x < 1 << n for x in words), "invalid input")
    expected = [goal(n, x) for x in words]

    def column(xs, i):
        return sum(1 << t for t, x in enumerate(xs) if x >> i & 1)

    raw = [column(words, i) for i in range(n)]
    desired = [column(expected, i) for i in range(n)]

    def profile(i, bits):
        # Positive means all wrong bits are ones. Negative means all are zeroes.
        high = bits & ~desired[i]
        low = desired[i] & ~bits
        if high and low:
            return None
        return high - low

    # An edge of the first layer gives one requirement per erroneous column.
    # An idle is stored as an edge with equal endpoints.
    records = []
    for i in range(n):
        for j in range(i, n):
            a = profile(i, raw[i] & raw[j])
            b = profile(j, raw[i] | raw[j]) if i != j else 0
            if a is not None and b is not None:
                requests = tuple(v for v in (a, b) if v)
                records.append(((1 << i) | (1 << j), i, j, requests))

    def search(free, pending):
        if not free:
            return () if not pending else None
        at = {i: [] for i in range(n) if free >> i & 1}
        supply = {p: [] for p in pending}
        for rec in records:
            used, i, j, requests = rec
            if used & free != used:
                continue
            at[i].append(rec)
            if i != j:
                at[j].append(rec)
            for r in requests:
                if -r in supply:
                    supply[-r].append(rec)
        # Each free wire needs a record. Each unpaired requirement needs
        # its opposite. Choose the shortest such list and try all choices.
        options = min(at.values(), key=len)
        for r, candidates in supply.items():
            if len(candidates) < pending[r]:
                return None
            if len(candidates) < len(options):
                options = candidates
        for used, i, j, requests in options:
            more = pending.copy()
            for r in requests:
                if -r in more:
                    more[-r] -= 1
                    if not more[-r]:
                        del more[-r]
                else:
                    more[r] += 1
            tail = search(free ^ used, more)
            if tail is not None:
                return ((i, j),) + tail
        return None

    choices = search((1 << n) - 1, Counter())
    if choices is None:
        return None
    first = tuple(sorted((i, j) for i, j in choices if i != j))
    intermediate = [simulate(x, (first,)) for x in words]
    bucket = defaultdict(list)
    for i in range(n):
        token = profile(i, column(intermediate, i))
        if token:
            bucket[token].append(i)
    last = tuple(sorted((i, j) for r in list(bucket) if r > 0
                        for i, j in zip(bucket[r], bucket[-r])))
    rows = (first, last)
    legal(n, rows)
    require(all(simulate(x, rows) == goal(n, x) for x in words), "invalid solution")
    return rows
