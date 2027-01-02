"""Membership learner for overlapping groups. Python 3.10+, standard library.

Only the dimension, numbers and a callable word oracle are inputs. Words and
sets of positions are integers. An internal node is (one_bit, low, high).
No masks, groups, gate tables, ranks of restrictions or witnesses are inputs.
Small dimensions use uniform exhaustive samples when these cost less than
the discrepancy construction. All paths through the output are ordinary.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path
from sys import path

SOURCE = Path(__file__).resolve().parents[2] / "repetition" / "code"
path.insert(0, str(SOURCE))
from batches import discrepancy_words


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def cube(mask):
    """Subsets in increasing numerical order, including both endpoints."""
    x = 0
    while True:
        yield x
        if x == mask:
            return
        x = (x - mask) & mask


def binary_log(x):
    """Ceiling of log2 on rationals at least one."""
    return ((x.numerator - 1) // x.denominator).bit_length()


def tiny(t):
    return Fraction(1, 1 << t)


class Certificates:
    """Cache covering the whole original cube, including all later faces."""

    def __init__(self, n, oracle):
        self.full = (1 << n) - 1
        self.oracle = oracle
        self.rows = []
        self.queries = 0

    def ask(self, x):
        answer = self.oracle(x)
        self.queries += 1
        if answer not in (0, 1):
            raise ValueError("expected a binary label")
        return int(answer)

    def __call__(self, x):
        for sign, row in self.rows:
            if x & row == sign * row:
                return sign
        sign = self.ask(x)
        row = x if sign else x ^ self.full
        for i in bits(row):
            smaller = row ^ i
            if self.ask(smaller if sign else smaller ^ self.full) == sign:
                row = smaller
        self.rows.append((sign, row))
        return sign


def splice_factors(free, fails):
    """Finest Cartesian factors using a masked existence test.

    fails(c,m) asks for two solutions agreeing off c|m whose splice on c
    fails. Every current block refines each valid product partition.
    """
    parts = list(bits(free))
    while True:
        for first, c in enumerate(parts):
            outside = free ^ c
            if not fails(c, outside):
                continue
            names = tuple(bits(outside))
            lo, hi = 0, len(names)
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if fails(c, sum(names[:mid])):
                    hi = mid
                else:
                    lo = mid
            j = names[lo]
            second = next(i for i, p in enumerate(parts) if p & j)
            parts[first] |= parts[second]
            parts.pop(second)
            break
        else:
            return tuple(parts)


def product_blocks(free, event, depth):
    """Non-full factors of a nonempty two-query event.

    A pair of words z,z' agreeing off C union M is generated from one
    word on all free bits and a fresh copy of C union M. Six paths of
    length at most depth certify a witness. A missing one-bit direction
    characterizes a full singleton factor.
    """
    precision = 6 * depth + 1
    delta = tiny(precision)
    n = free.bit_length()
    if free.bit_count() <= precision:
        yes = frozenset(x for x in cube(free) if event(x))

        def fails(c, m):
            # Each fiber with the same outside entries must be rectangular.
            fibers = {}
            for x in yes:
                key = x & ~(c | m)
                rows, cols, entries = fibers.setdefault(key, (set(), set(), []))
                rows.add(x & c)
                cols.add(x & m)
                entries.append(x)
            return any(len(a) * len(b) > len(z) for a, b, z in fibers.values())

        def essential(i):
            return any(x ^ i not in yes for x in yes)
    else:
        def fails(c, m):
            copies = c | m
            for word in discrepancy_words(free | (copies << n), delta):
                x = word & free
                y = (x & ~copies) | ((word >> n) & copies)
                if event(x) and event(y) and not event((x & c) | (y & ~c)):
                    return True
            return False

        def essential(i):
            return any(event(x) != event(x | i)
                       for x in discrepancy_words(free ^ i, delta))
    return tuple(c for c in splice_factors(free, fails)
                 if c.bit_count() > 1 or essential(c))


def unions(blocks, width):
    """Enumerate unions with no run through oversized subsets."""
    current = [0]
    for c in blocks:
        current += [v | c for v in current
                    if v.bit_count() + c.bit_count() <= width]
    return current


def support_from_activity(free, label, active, depth, width):
    """Ask for changing edges with two active endpoints."""
    found = 0
    if free.bit_count() <= 6 * depth + 1:
        live = {x for x in cube(free) if active(x)}
        for j in bits(free):
            if any(not x & j and (x | j) in live and label(x) != label(x | j)
                   for x in live):
                found |= j
                if found.bit_count() > width:
                    return 0
        return found
    delta = tiny(6 * depth + 1)
    for j in bits(free):
        if any(active(x) and active(x | j) and label(x) != label(x | j)
               for x in discrepancy_words(free ^ j, delta)):
            found |= j
            if found.bit_count() > width:
                return 0
    return found


def switch_list(free, label, width, t, depth):
    """Include every nonempty private switch of activity at least 2^-t."""
    if not free or label(0) == label(free):
        return frozenset()
    p = tiny(width + t - 1)
    answer = set()
    for i in bits(free):
        rest = free ^ i

        def on_edge(x):
            return label(x) != label(x | i)

        count = total = 0
        for x in discrepancy_words(rest, p * tiny(2 * depth + 2)):
            if on_edge(x):
                count += 1
                if count == 1:
                    witness = x
            total += 1
        if 2 * count < p * total:
            continue
        parts = product_blocks(rest, on_edge, depth)
        for chosen in unions(parts, width - 1):
            remain = rest ^ chosen
            # A single satisfying word supplies a successful assignment
            # on every possible internal selection of factors.
            a = witness & chosen
            def active(x):
                return on_edge((x & remain) | a)
            group = support_from_activity(free, label, active, depth, width)
            if group:
                answer.add(group)
    return frozenset(answer)


def masks(free, depth, width, ell, t):
    """Pins, remaining positions and probability weight of an overwrite mask."""
    n = free.bit_length()
    # At most 2^(2d) path pairs, with at most 4^(2d+b+ell) terms
    # each. The subcube of requirements is estimated as well.
    exponent = 6 * depth + 3 * width + 4 * ell + t + 4
    if free.bit_count() <= exponent:
        # Collapse the unused bit for each position left free.
        for pinned in cube(free):
            weight = tiny(free.bit_count() + pinned.bit_count())
            for ones in cube(pinned):
                yield ones, free ^ pinned, weight
        return
    universe = free | (free << n)
    precision = tiny(exponent)
    # The same deterministic word family is iterated twice, with no storage.
    size = sum(1 for _ in discrepancy_words(universe, precision))
    for word in discrepancy_words(universe, precision):
        pinned = word & free
        yield (word >> n) & pinned, free ^ pinned, Fraction(1, size)


def after_pins(free, get_sets, width, ell, t, depth):
    """Only the frequency of a support across masks matters."""
    if ell == 0:
        return get_sets(0, free, t)
    hits = Counter()
    for high, rest, mass in masks(free, depth, width, ell, t):
        for group in get_sets(high, rest, t + 1):
            hits[group] += mass
    cutoff = tiny(2 * ell + width + t + 2)
    return frozenset(group for group, value in hits.items() if value >= cutoff)


def proposals(sets, width, degree):
    """Try subsets of unions of up to degree+1 sets from the list."""
    available = tuple(sorted(sets))
    used = set()
    for k in range(1, min(len(available), degree + 1) + 1):
        for choice in combinations(available, k):
            group = 0
            for s in choice:
                group |= s
            if group not in used:
                used.add(group)
                yield from (v for v in cube(group)
                            if v and v.bit_count() <= width)


@dataclass(frozen=True)
class Result:
    tree: tuple | int
    queries: int
    certificates: tuple
    estimated_error: Fraction
    leaves: int
    depth: int
    faces: int
    lists: int


def expand(best, free):
    """Copy every use of a continuation, even if the optimizer shared it."""
    pending = [(0, free)]
    trees = []
    while pending:
        current = pending.pop()
        if isinstance(current, int):
            high, low = trees.pop(), trees.pop()
            trees.append((current, low, high))
        else:
            ones, avail = current
            i = best[current][3]
            if i <= 0:
                trees.append(-i)
            else:
                pending.extend((i, (ones | i, avail ^ i), (ones, avail ^ i)))
    return trees.pop()


def predict(tree, x):
    while isinstance(tree, tuple):
        i, low, high = tree
        tree = high if i & x else low
    return tree


def learn(n, s, epsilon, oracle, *, width, rank, degree, logical_depth=None):
    """Fit the best ordinary splits supported by the reached faces.

    width bounds group size. rank is a common *lower bound* on the
    decision tree ranks of private restrictions. degree bounds how many
    other groups a group meets. Optional logical_depth supplies a separate
    depth guarantee on the outer rule. Never pass it without such a bound.
    """
    for a, minimum in ((n, 0), (s, 1), (width, 1), (rank, 2), (degree, 0)):
        if type(a) is not int or a < minimum:
            raise ValueError("invalid integer parameter")
    eps = Fraction(epsilon)
    if not 0 < eps < 1:
        raise ValueError("use a tolerance between 0 and 1")
    answers = Certificates(n, oracle)
    full = answers.full
    label = cache(answers)
    if label(0) == label(full):
        return Result(label(0), answers.queries, tuple(answers.rows),
                      Fraction(0), 1, 0, 1, 0)
    q = min(n, (s.bit_length() - 1) // (rank - 1))
    if logical_depth is not None:
        if type(logical_depth) is not int or logical_depth < 1:
            raise ValueError("logical_depth must be positive")
        q = min(q, logical_depth)
    if q == 0 or rank > width:
        raise ValueError("nonconstant target contradicts these bounds")
    width = min(n, width)
    degree = min(n - 1, degree)
    d = min(n, q * width)
    t = binary_log(4 * q * width / eps)
    probe = t + degree + binary_log(degree + 1)

    @cache
    def restricted(ones, free, p):
        return switch_list(free, lambda x: label(ones | x), width, p, d)

    level = {(0, full)}
    reached = set(level)
    list_count = 0
    for _ in range(q):
        following = set()
        for ones, free in sorted(level):
            if not free or label(ones) == label(ones | free):
                continue
            if free.bit_count() <= width:
                trials = tuple(g for g in cube(free) if g)
            else:
                found = after_pins(
                    free, lambda x, v, p: restricted(ones | x, v, p),
                    width, degree * width, probe, d)
                trials = set(proposals(found, width, degree))
                list_count += 1
            for g in trials:
                for values in cube(g):
                    child = (ones | values, free ^ g)
                    if child not in reached:
                        following.add(child)
        reached.update(following)
        level = following
        if not level:
            break

    # A score is (estimated error, leaves, depth, decision).
    # Every earlier permitted batch is available through its subsets.
    best = {}
    for (ones, free) in sorted(reached, key=lambda pair: pair[1]):
        if label(ones) == label(ones | free):
            score = (Fraction(0), 1, 0, -label(ones))
        else:
            positives = rows = 0
            for x in discrepancy_words(free, eps / (8 * s)):
                positives += label(ones | x)
                rows += 1
            mean = Fraction(positives, rows)
            score = min((mean, 1, 0, 0), (1 - mean, 1, 0, -1))
            for i in bits(free):
                lo = best.get((ones, free ^ i))
                hi = best.get((ones | i, free ^ i))
                if lo and hi:
                    score = min(score, ((lo[0]+hi[0])/2, lo[1]+hi[1],
                                        1+max(lo[2], hi[2]), i))
        best[ones, free] = score
    cost, leaves, height, _ = best[0, full]
    return Result(expand(best, full), answers.queries, tuple(answers.rows),
                  cost, leaves, height, len(reached), list_count)
