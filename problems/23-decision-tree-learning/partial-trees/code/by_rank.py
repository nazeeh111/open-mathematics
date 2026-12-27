"""Learn a tree of bounded rank from statistics of uniform words.

No tree or name of a relevant bit is supplied to the routines below.
A leaf is a bool. A test is a tuple (one-hot bit, zero child, one child).
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, comb, isqrt

from sampling import check, log_up, positions


def predict(tree, word):
    while type(tree) is not bool:
        bit, lo, hi = tree
        tree = hi if word & bit else lo
    return tree


def describe(tree):
    """Walk all occurrences. Check freshness and compute the actual rank."""
    stack = [(tree, 0, False)]
    ranks = []
    tests = leaves = depth = 0
    while stack:
        v, used, done = stack.pop()
        if done:
            a, b = ranks.pop(), ranks.pop()
            ranks.append(max(a, b)+int(a == b))
        elif type(v) is bool:
            depth = max(depth, used.bit_count())
            leaves += 1
            ranks.append(0)
        else:
            i, lo, hi = v
            check(i > 0 and i & (i-1) == 0 and not i & used, 'invalid or repeated test')
            tests |= i
            stack.extend(((v, used, True), (hi, used | i, False), (lo, used | i, False)))
    check(len(ranks) == 1, 'stack')
    return dict(rank=ranks[0], leaves=leaves, depth=depth, tested=tests.bit_count())


@dataclass(frozen=True)
class Limits:
    n: int
    r: int
    eps: Fraction

    def __post_init__(self):
        check(self.n >= 1 and 1 <= self.r <= self.n and 0 < self.eps < 1, 'parameters')

    @property
    def depth(self):
        return 3*(self.r+log_up(16/self.eps))

    @property
    def width(self):
        return sum(comb(32*self.depth, j) for j in range(self.r+1))

    @property
    def mass(self):
        return self.eps/(64 << self.depth)

    @property
    def tau(self):
        return self.mass/(8*self.width)

    @property
    def examples(self):
        # Failure probability at most 1/6 for all tests simultaneously.
        bits = (self.depth+1)*(2*self.n+1).bit_length()+6
        return ceil(8*bits/self.tau**2)


def solve(free, depth, rank, stop):
    """stop(pinned, ones) returns a Boolean label or None.

    The two children always see the same list of remaining variables.
    A rank-zero failure is distinct from a negative leaf.
    """
    stats = Counter()

    def visit(open_bits, ones, d, k):
        stats['calls'] += 1
        b = stop(free ^ open_bits, ones)
        if b is not None:
            return bool(b)
        if d == 0:
            stats['at_limit'] += 1
            return False
        if k == 0:
            return None
        for i in positions(open_bits):
            for side in (0, 1):
                first = yield visit(open_bits ^ i, ones | (i*side), d-1, k-1)
                if first is None:
                    stats['rejected'] += 1
                    continue
                other = yield visit(open_bits ^ i, ones | (i*(1-side)), d-1, k)
                if other is None:
                    stats['committed_failures'] += 1
                    return None
                return (i, other, first) if side else (i, first, other)
        return None

    # A stack keeps the algorithm independent of the Python recursion limit.
    frames = [visit(free, 0, depth, rank)]
    result = None
    while frames:
        try:
            frames.append(frames[-1].send(result))
            result = None
        except StopIteration as end:
            result = end.value
            frames.pop()
    if result is not None:
        stats.update(describe(result))
        check(stats['rank'] <= rank and stats['depth'] <= depth, 'budget')
    return result, dict(stats)


def from_table(limits, influence, joint):
    """Both statistics are unconditional. No query is made by search."""
    tau = limits.tau
    head = sum(i for i in positions((1 << limits.n)-1) if influence(i) >= 2*tau)
    number = head.bit_count()
    if number > limits.width:
        return None, dict(retained=number, over_limit=True)
    cutoff = 2*limits.mass

    def stop(fixed, ones):
        for b in (False, True):
            if joint(fixed, ones, b) <= cutoff:
                return not b
        return None

    tree, log = solve(head, limits.depth, limits.r, stop)
    return tree, dict(retained=number, **log)


def counted(n, rows):
    """Statistics of (word, label, multiplicity) rows, with integer totals."""
    table = Counter()
    for x, b, m in rows:
        check(0 <= x < 1 << n and b in (False, True), 'word or label')
        check(type(m) is int and m > 0, 'positive multiplicity')
        table[x, bool(b)] += m
    total = sum(table.values())
    check(total, 'empty sample')

    def influence(i):
        same = sum(m for (x, b), m in table.items() if bool(x & i) == b)
        return Fraction(abs(2*same-total), total)

    def joint(fixed, ones, b):
        yes = sum(m for (x, y), m in table.items() if b == y and x & fixed == ones)
        return Fraction(yes, total)

    return influence, joint


def training(n, sample, length):
    """No bit position is a global sample index."""
    check(type(length) is int and length > 0, 'sample size')
    blocks = []
    left = length
    while left:
        size = min(2048, left)
        columns = {i: 0 for i in positions((1 << n)-1)}
        labels = 0
        for j in range(size):
            x, b = sample()
            check(0 <= x < 1 << n and b in (False, True), 'word or label')
            row = 1 << j
            if b:
                labels |= row
            for i in positions(x):
                columns[i] |= row
        blocks.append((columns, labels, (1 << size)-1))
        left -= size

    def influence(i):
        diff = sum((labels ^ cols[i]).bit_count() for cols, labels, _ in blocks)
        return Fraction(abs(length-2*diff), length)

    def joint(fixed, ones, b):
        hits = 0
        for cols, labels, full in blocks:
            rows = labels if b else labels ^ full
            for i in positions(fixed):
                rows &= cols[i] if ones & i else cols[i] ^ full
            hits += rows.bit_count()
        return Fraction(hits, length)

    return influence, joint


def pilot(limits, sample, count, round_number=0):
    """A small trial may save examples. Accept only on fresh validation."""
    check(0 < count <= limits.examples, 'pilot size')
    corr, joint = training(limits.n, sample, count)
    cut = Fraction(isqrt(16*count), count)
    head = sum(i for i in positions((1 << limits.n)-1) if corr(i) >= cut)
    if head.bit_count() > limits.width:
        return None, dict(training=count, over_limit=True)

    def witnessed(fixed, ones):
        for b in (False, True):
            if not joint(fixed, ones, b):
                return not b
        return None

    tree, log = solve(head, limits.depth, limits.r, witnessed)
    info = dict(training=count, retained=head.bit_count(), **log)
    if tree is None:
        return None, info
    size = ceil((8+2*round_number)/limits.eps**2)
    errors = sum(predict(tree, x) != b for x, b in (sample() for _ in range(size)))
    info.update(validation=size, mistakes=errors)
    if 2*errors <= size*limits.eps:
        return tree, info
    return None, info


def examples(n, rank, epsilon, sample, trial_size=None):
    """Read fresh uniform examples. The worst-case bound can be very large.

    The default tries increasing validated batches. For a direct run of
    the proof's bound use trial_size=0. All accepted pilots use fresh
    validation with total failure probability at most sum exp(-4-j).
    """
    limits = Limits(n, min(n, rank), Fraction(epsilon))
    maximum = limits.examples
    count = 4096 if trial_size is None else trial_size
    check(type(count) is int and 0 <= count <= maximum, 'trial size')
    prior = []
    while count and count < maximum:
        tree, info = pilot(limits, sample, count, len(prior))
        if tree is not None:
            if prior:
                info['earlier'] = prior
            return tree, dict(accepted='validation', **info)
        prior.append(info)
        count *= 2
    table = training(n, sample, maximum)
    tree, log = from_table(limits, *table)
    if tree is None:
        return False, dict(accepted='fallback', training=maximum, earlier=prior, **log)
    return tree, dict(accepted='full', training=maximum, earlier=prior, **log)
