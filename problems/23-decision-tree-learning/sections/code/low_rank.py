"""Find groups using hidden low-rank sections. Exact arithmetic throughout.

A Boolean table is not required. For a full learner the same certificate
cache must serve every call, on every face. An oracle passed here already
includes any previously fixed answers. Positions are one-bit masks.

The public routines are trial(), independent_columns() and low_rank().
The bit budgets in this file are conservative. For small cubes, whenever
the full uniform multiset is cheaper, the generator uses it directly.
"""

from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from itertools import chain

from groups import binary_log, bits, cube, discrepancy_words, tiny


@lru_cache(maxsize=32768)
def rank(rows):
    """Rational row rank by fraction-free elimination, in pivot order."""
    basis = []
    for line in rows:
        for i, v in basis:
            if line[i]:
                line = tuple(x*v[i] - y*line[i] for x, y in zip(line, v, strict=True))
        if any(line):
            pivot = next(i for i, x in enumerate(line) if x)
            basis.append((pivot, line))
    return len(basis)


def clipped(rows, k, r):
    if k == r or rank(rows) >= k:
        return rows
    return ((0,) * r,) * len(rows)


def join(left, right):
    return tuple(a+b for a, b in zip(left, right, strict=True))


def order(graph):
    """Strong components with their strict successors, sinks first."""
    reach = {i: graph[i] | i for i in graph}
    for k in graph:
        for i in graph:
            if reach[i] & k:
                reach[i] |= reach[k]
    done = 0
    while done.bit_count() < len(graph):
        for i in graph:
            if done & i:
                continue
            c = sum(j for j in graph if (reach[i] & j) and (reach[j] & i))
            after = reach[i] & ~c
            if not after & ~done:
                yield c, after
                done |= c
                break
        else:
            raise AssertionError("missing sink")


def choices(graph, disabled, remaining, budget):
    """One entry per surviving closed set. Forced rejections cost nothing."""
    cutoff = tiny(budget)
    live = {0: Fraction(1)}
    for c, after in order(graph):
        prob = tiny(c.bit_count())
        new = {}
        for selected, weight in live.items():
            if (disabled & c or after & ~selected or
                    (selected | c).bit_count() > remaining):
                new[selected] = weight
            else:
                if weight * prob >= cutoff:
                    new[selected | c] = weight * prob
                if weight * (1 - prob) >= cutoff:
                    new[selected] = weight * (1 - prob)
        live = new
    return live


class Plan:
    """Parameters of one known-rank preliminary list."""
    def __init__(self, s, width, r, t):
        if min(s, width, r) < 1 or t < 0:
            raise ValueError("positive s, width and r, nonnegative t required")
        self.width, self.r, self.t = width, r, t
        self.T = t + (r - 1) * width + 4
        self.pool_error = tiny(width + t + 3) / r
        self.alpha = tiny(width + self.T)
        m = r*r + 1
        x = 3*self.T + (m + 5)*width + 10 + 2*binary_log(m)
        self.theta = tiny(x + (r + 1)*width + 3)
        self.branch_budget = width + 3*(8*self.T + r*r)
        self.precision = 64*(r+2)**5*(width+t+1+binary_log(2*s))

    def sample(self, free):
        if free.bit_count() <= self.precision:
            return cube(free)
        return discrepancy_words(free, tiny(self.precision))

    def accepts(self, free, event, threshold):
        """Exact comparison with a common deterministic multiset."""
        if (free.bit_count() <= self.precision and
                tiny(free.bit_count()) >= threshold):
            return any(event(x) for x in cube(free))
        total = good = 0
        for x in self.sample(free):
            total += 1
            good += int(event(x))
        return good >= threshold * total


def trial(label, free, cols, plan, pool, *, trace=None):
    """Run one column trial. cols are assignments outside free, in order."""
    r, w = plan.r, plan.width
    if len(cols) != r or any(c & free for c in cols):
        raise ValueError("column dimensions or masks disagree")
    stats = Counter() if trace is None else trace
    n = free.bit_length()
    stages = [(0, 0)]
    done, answers = set(), set()

    @cache
    def read(z):
        return tuple(int(label(z | c)) for c in cols)

    def run_stage(a, previous):
        if a.bit_count() > w:
            return
        rest = free ^ a

        @cache
        def block(z):
            return tuple(read(z | x) for x in cube(a))

        # Find the largest rank with enough empirical mass.
        k = next((h for h in range(r, previous, -1) if plan.accepts(
            rest, lambda z: rank(block(z)) >= h, plan.alpha/2)), 0)
        if not k or a in done:
            return
        done.add(a)
        stats["stages"] += 1
        graph = {}
        for j in bits(rest):
            def varies(z):
                m = block(z)
                return (k == r or rank(m) >= k) and m != block(z ^ j)
            if plan.accepts(rest, varies, plan.alpha/2):
                graph[j] = 0
        disabled = 0

        @cache
        def stack(c, z, clip):
            return tuple(chain.from_iterable(
                clipped(block(z | x), k, r) if clip else block(z | x)
                for x in cube(c)))

        @cache
        def raises(c):
            return k < r and plan.accepts(
                rest ^ c, lambda z: rank(stack(c, z, False)) > k, plan.theta)

        @cache
        def test(c, mask):
            stats["mask tests"] += 1
            available = rest ^ c
            def differs(word):
                left = word & available
                right = (left & ~mask) | ((word >> n) & mask)
                return rank(join(stack(c, left, True), stack(c, right, True))) > k
            return plan.accepts(available | (mask << n), differs, plan.theta)

        while True:
            for c, _ in order(graph):
                if c & disabled or (a | c).bit_count() > w:
                    disabled |= c
                    continue
                if raises(c):
                    if c & pool:
                        stages.append((a | c, k))
                        stats["component jumps"] += 1
                    disabled |= c
                    continue
                if test(c, 0):
                    disabled |= c
                    continue
                mask = rest ^ c
                for i in bits(c):
                    mask &= ~graph[i]
                if not test(c, mask):
                    continue
                names = tuple(bits(mask))
                lo, hi = 0, len(names)
                while hi - lo > 1:
                    mid = (lo + hi)//2
                    if test(c, sum(names[:mid])):
                        hi = mid
                    else:
                        lo = mid
                j = names[lo]
                if j in graph:
                    graph[c & -c] |= j
                    stats["edges"] += 1
                else:
                    disabled |= c
                    stats["ineligible conflicts"] += 1
                break
            else:
                break

        for selected in choices(graph, disabled, w-a.bit_count(), plan.branch_budget):
            nxt = a | selected
            if k == r:
                if nxt:
                    answers.add(nxt)
            elif selected:
                stages.append((nxt, k))
        block.cache_clear()
        stack.cache_clear()
        test.cache_clear()
        raises.cache_clear()

    while stages:
        a, previous = stages.pop()
        if a not in done:
            run_stage(a, previous)
    return answers


def column_masks(free, plan):
    """Aggregate equal trials. The word on all unanimous bits is resampled."""
    n = free.bit_length()
    r = plan.r
    universe = sum(free << (j*n) for j in range(r))
    masks = Counter()
    for word in plan.sample(universe):
        x = tuple((word >> (j*n)) & free for j in range(r))
        pinned = 0
        for y in x[1:]:
            pinned |= x[0] ^ y
        # Permuting columns commutes with all tests, including clipping.
        cols = tuple(sorted(y & pinned for y in x))
        masks[free ^ pinned, cols] += 1
    return masks


def independent_columns(label, free, s, width, r, t, *, trace=None):
    """Include all relevant blocks of rank r and spanning probability >=2^-t."""
    if not free:
        return {0}
    plan = Plan(s, width, r, t)
    pool = sum(j for j in bits(free) if plan.accepts(
        free ^ j, lambda z: label(z) != label(z | j), 4 * plan.pool_error))
    masks = column_masks(free, plan)
    total = sum(masks.values())
    hits = Counter()
    for (q, cols), weight in sorted(masks.items()):
        if not q or len(set(cols)) < r:
            continue
        for u in trial(label, q, cols, plan, pool, trace=trace):
            hits[u] += weight
    return {0} | {u for u, count in hits.items() if count << plan.T >= total}


def tolerance_bits(r):
    """A conservative c_r for the preliminary approximation theorem."""
    return 64*(r+2)**2


def low_rank(label, free, s, width, bound, influence_bits):
    """Include a subset covering all high-influence positions of each block.

    width and bound are upper bounds on the number of names and the
    real matrix rank. The influence cutoff is 2^(-influence_bits).
    The routines are intended for small instances. Large public bit
    bounds make the asymptotic algorithm expensive.
    """
    if bound < 1 or width < 1 or influence_bits < 0:
        raise ValueError("invalid rank, width or influence cutoff")
    n = free.bit_count()
    b = width + influence_bits + 1
    c = tolerance_bits(bound) + 4
    # Each positive mass of retained columns is also >=2^-n.
    answer = {0}
    upper = min(n, influence_bits + bound + 1)
    for r in range(1, bound + 1):
        if r > 1:
            upper = min(r*n, upper + c*(b + upper) + bound + 1)
        if r > 1 << min(width, n):
            break
        for t in range(upper + 1):
            answer.update(independent_columns(label, free, s, width, r, t))
    return answer
