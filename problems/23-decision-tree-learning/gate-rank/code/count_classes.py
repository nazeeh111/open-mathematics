"""Exact membership learner using the counts in interchangeable groups.

Only n, s and the bit-mask oracle are supplied. There is no promise of a
polynomial bound for all targets. The weight of the feasible sets of true
classes bounds every pass, including classes not yet distinguished.
"""

from bisect import bisect_right
from collections import Counter, deque
from dataclasses import dataclass
from math import comb, prod

from trees import bits, demand, leaves, unfold


@dataclass(frozen=True, slots=True)
class Group:
    mask: int
    levels: tuple

    @property
    def reserve(self):
        a = self.levels[0]-1
        b = self.mask.bit_count()-self.levels[-1]
        return comb(a+b, a)

    @property
    def price(self):
        return 1+sum(comb(self.mask.bit_count()+1, j) for j in self.levels)

    def category(self, count):
        return bisect_right(self.levels, count)


def merge(rows):
    active = 0
    for row in rows:
        active |= row
    return active


def swap(row, i, j):
    return row ^ (i | j) if bool(row & i) != bool(row & j) else row


def groups(pair):
    """Equivalence classes for the two current lists, given as sets."""
    neg, pos = pair
    active = merge(pos) | merge(neg)
    result = []
    while active:
        i = active & -active
        group = i
        for j in bits(active ^ i):
            if all(swap(x, i, j) in rows for rows in pair for x in rows):
                group |= j
        levels = tuple(sorted({(x & group).bit_count() for x in pos if x & group}))
        other = {(x & group).bit_count() for x in neg if x & group}
        demand(levels and {group.bit_count()+1-t for t in levels} == other,
               'incomplete threshold witnesses')
        result.append(Group(group, levels))
        active ^= group
    return tuple(result)


def measure(parts, s):
    """Optional calculation of the sum over feasible sets, using integer keys."""
    sums = Counter({1: 1})
    for g in parts:
        w, q = g.reserve, g.price
        for prev, total in list(sums.items()):
            if prev*w <= s:
                sums[prev*w] += total*q
    return sum(sums.values())


def decision(pair, parts, s, stats):
    """Depth-first search on logical categories. No recursion-limit assumption."""
    limits = tuple(g.reserve for g in parts)
    counts = tuple(len(g.levels)+1 for g in parts)
    profiles = []
    for b, rows in enumerate(pair):
        bank = set()
        for x in rows:
            word = x if b else ~x
            bank.add(tuple(g.category((word & g.mask).bit_count()) for g in parts))
        profiles.append(sorted(bank))

    def live(state, b):
        if b:
            return any(all(y < 0 or y >= z for y, z in zip(state, row))
                       for row in profiles[1])
        return any(all(y < 0 or y <= z for y, z in zip(state, row))
                   for row in profiles[0])

    book = {}
    start = (-1,)*len(parts)

    def choose(state, cost):
        stats['states'] += 1
        if not live(state, 1):
            book[state] = 0
            return
        if not live(state, 0):
            book[state] = 1
            return
        for j, current in enumerate(state):
            if current != -1 or cost*limits[j] > s:
                continue
            stats['candidates'] += 1
            children = []
            for value in range(counts[j]):
                child = state[:j]+(value,)+state[j+1:]
                if child not in book:
                    yield child, cost*limits[j]
                if book[child] is None:
                    stats['failed'] += 1
                    break
                children.append(child)
            else:
                book[state] = j, tuple(children)
                return
        book[state] = None

    stack = [choose(start, 1)]
    while stack:
        pending = next(stack[-1], None)
        if pending is None:
            stack.pop()
        else:
            stack.append(choose(*pending))
    demand(book[start] is not None, 'comparison budget violated')
    return start, book


def expand(parts, start, book, stats):
    """Allocate a new physical subtree even when the logical state repeats."""
    def step(state):
        stats['nodes'] += 1
        key, remaining, ones = state
        while True:
            job = book[key]
            if isinstance(job, int):
                return job
            j, children = job
            g = parts[j]
            if remaining is None:
                remaining = g.mask
            low = g.category(ones)
            high = g.category(ones+remaining.bit_count())
            if low == high:
                key, remaining, ones = children[low], None, 0
                continue
            i = remaining & -remaining
            tail = remaining ^ i
            return i, (key, tail, ones), (key, tail, ones+1)

    return unfold((start, None, 0), step)


def learn(n, s, ask, stats=None):
    """Return an ordinary exact tree. The oracle receives integers in [0, 2^n)."""
    demand(n >= 0 and s >= 1, 'invalid parameters')
    full = (1 << n)-1
    data = Counter()
    pair = set(), set()
    queue = deque()
    cache = {}

    def query(x):
        demand(0 <= x <= full, 'membership word outside cube')
        if x not in cache:
            cache[x] = ask(x)
            data['queries'] += 1
            demand(cache[x] in (0, 1), 'non-Boolean answer')
        return int(cache[x])

    def finish(tree):
        if stats is not None:
            stats.update(data)
        return tree

    def forces(b, row):
        return query(row if b else full ^ row) == b

    def store(b, row):
        if row in pair[b]:
            return
        pair[b].add(row)
        queue.append((b, row))
        data['primes'] += 1
        demand(data['primes'] <= s, 'too many primes for supplied budget')

    def shrink(b, x):
        row = x if b else full ^ x
        demand(forces(b, row), 'input for minimization')
        for i in bits(row):
            if forces(b, row ^ i):
                row ^= i
        demand(row not in pair[b], 'no new prime')
        store(b, row)

    def saturate():
        while queue:
            b, row = queue.popleft()
            for i in bits(row):
                if not any(y & row == i for y in pair[1-b]):
                    base = row ^ i
                    shrink(1-b, base if b else full ^ base)
                    data['witnesses'] += 1
                for j in bits(full ^ row):
                    image = row ^ i ^ j
                    if image in pair[b] or not forces(b, image):
                        continue
                    if all(not forces(b, image ^ k) for k in bits(image)):
                        store(b, image)
                        data['exchanges'] += 1

    if query(0) == query(full):
        return finish(query(0))
    shrink(1, full)
    shrink(0, 0)
    while True:
        saturate()
        parts = groups(pair)
        data['passes'] += 1
        data['classes'] = len(parts)
        data['max_classes'] = max(data['max_classes'], len(parts))
        start, book = decision(pair, parts, s, data)
        data['largest_table'] = max(data['largest_table'], len(book))
        tree = expand(parts, start, book, data)
        for tested, ones, b in leaves(tree):
            x = ones if b else ones | (full ^ tested)
            if query(x) != b:
                shrink(1-b, x)
                break
        else:
            return finish(tree)
