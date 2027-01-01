"""Deterministic learning from membership queries to an increasing function.

learn_average uses short pivotal pairs and minimizes their mean survival.
learn_exact uses every pivotal pair and minimizes the largest leaf weight.
The input to either learner is a word oracle and numerical promises only.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache


@dataclass(frozen=True)
class Batch:
    """One optimization. Integer leaves in this plan are residual costs."""

    tree: int | tuple
    initial: int
    score: Fraction
    allowed: int
    states: int


@dataclass(frozen=True)
class Learned:
    """A classifier with 0/1 leaves. Batch statistics refer to the final pass."""

    tree: int | tuple
    primes: tuple
    queries: int
    batches: int
    states: int
    leaves: int
    depth: int
    marked_mass: Fraction


def _natural(x):
    if not isinstance(x, int) or x < 0:
        raise ValueError("expected a nonnegative integer")
    return x


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def _ceil_log2(x):
    """Exact for rational x >= 1."""
    p, q = x.numerator, x.denominator
    return ((p - 1) // q).bit_length()


def _expand(start, step):
    """Write a fresh ordered tree. A pending bit joins its two finished children."""
    pending, finished = [start], []
    while pending:
        state = pending.pop()
        if isinstance(state, int):
            high, low = finished.pop(), finished.pop()
            finished.append((state, low, high))
        else:
            result = step(*state)
            if isinstance(result, int):
                finished.append(result)
            else:
                bit, low, high = result
                pending.extend((bit, high, low))
    return finished.pop()


def pivots(primes, limit=None):
    """Pair a positive mask with a negative mask only at a singleton overlap."""
    if limit is not None:
        _natural(limit)
    positive, negative = [], []
    for sign, row in primes:
        _natural(row)
        if sign not in (0, 1):
            raise ValueError("a prime needs a binary label")
        if limit is None or row.bit_count() <= limit:
            (positive if sign else negative).append(row)
    return tuple((p, n) for p in positive for n in negative
                 if (p & n).bit_count() == 1)


def allowed_bits(pairs, *, weighted=False, delta=0):
    """Compute the fixed incidence filter on the starting face of one batch."""
    delta = Fraction(delta)
    if not 0 <= delta <= 1:
        raise ValueError("incidence threshold must lie in [0,1]")
    counts, by_row = {}, {}
    total = 0
    for p, n in pairs:
        pivot = _natural(p) & _natural(n)
        if pivot.bit_count() != 1:
            raise ValueError("a pivotal pair must overlap in exactly one bit")
        weight = 1 << (p | n).bit_count() if weighted else 1
        total += weight
        # Add both row incidences and subtract the singleton counted twice.
        # This scans a long repeated row just once.
        by_row[p] = by_row.get(p, 0) + weight
        by_row[n] = by_row.get(n, 0) + weight
        counts[pivot] = counts.get(pivot, 0) - weight
    for row, weight in by_row.items():
        for bit in _bits(row):
            counts[bit] = counts.get(bit, 0) + weight
    return sum(bit for bit, mass in counts.items()
               if mass * delta.denominator >= total * delta.numerator)


def best_batch(pairs, depth, *, weighted=False, delta=0):
    """Minimize the mean count or the worst residual weight over filtered tests.

    Each entry is a pair of residual masks. Equal entries retain separate
    identities. The state records tests already used and identities still live.
    """
    pairs = tuple(pairs)
    allowed = allowed_bits(pairs, weighted=weighted, delta=delta)
    cap = min(_natural(depth), allowed.bit_count())
    unions = [p | n for p, n in pairs]

    def failures(side):
        by_row, by_bit = {}, {}
        for i, pair in enumerate(pairs):
            row = pair[side] & allowed
            by_row[row] = by_row.get(row, 0) | (1 << i)
        for row, identities in by_row.items():
            for bit in _bits(row):
                by_bit[bit] = by_bit.get(bit, 0) | identities
        return by_bit

    fails_low, fails_high = failures(0), failures(1)

    def priority(bit):
        return -(fails_low.get(bit, 0) & fails_high.get(bit, 0)).bit_count()

    order = sorted(_bits(allowed), key=priority)
    # Follow all zeros or all ones, whichever can kill fewer pairs per step.
    # Every survivor retains at least its direction, losing at most cap bits.
    hits = min(max(map(int.bit_count, failures.values()), default=0)
               for failures in (fails_low, fails_high))
    width = min(map(int.bit_count, unions), default=1)
    unit = 1 << max(1, width - cap) if weighted else 1

    def cost(tested, live):
        if not weighted:
            return live.bit_count()
        return sum(1 << (unions[i.bit_length() - 1] & ~tested).bit_count()
                   for i in _bits(live))

    def children(tested, live, bit):
        return ((tested | bit, live & ~fails_low.get(bit, 0)),
                (tested | bit, live & ~fails_high.get(bit, 0)))

    # Means are multiplied by two to the remaining depth, including when
    # stopping early. For a maximum no scaling is needed.
    root = (0, (1 << len(pairs)) - 1)
    memo = {}

    def optimize(tested, live):
        budget = cap - tested.bit_count()
        best = cost(tested, live) << (0 if weighted else budget)
        choice = 0
        if live and budget:
            floor = max(0, live.bit_count() - budget * hits) * unit
            for bit in order:
                if tested & bit:
                    continue
                low, high = children(tested, live, bit)
                if low[1] == high[1] == live:
                    continue  # The question touches no remaining pair.
                if low not in memo:
                    yield low
                left = memo[low][0]
                if left >= best:
                    continue
                if high not in memo:
                    yield high
                right = memo[high][0]
                value = max(left, right) if weighted else left + right
                if value < best:
                    best, choice = value, bit
                    if best == floor:
                        break
        memo[tested, live] = (best, choice)

    # Suspend the parent while solving an unseen child. The stack is explicit
    # so even a long chain does not depend on Python's recursion limit.
    pending = [optimize(*root)]
    while pending:
        child = next(pending[-1], None)
        if child is None:
            pending.pop()
        else:
            pending.append(optimize(*child))

    def step(tested, live):
        bit = memo[tested, live][1]
        if not bit:
            return cost(tested, live)
        return (bit, *children(tested, live, bit))

    score = Fraction(memo[root][0], 1 if weighted else 1 << cap)
    return Batch(_expand(root, step), cost(*root), score, allowed, len(memo))


def _remainder(x, divisor):
    while x.bit_length() >= divisor.bit_length():
        x ^= divisor << (x.bit_length() - divisor.bit_length())
    return x


@cache
def _modulus(degree):
    """Monic irreducible binary polynomial by trial division."""
    for candidate in range((1 << degree) + 1, 2 << degree, 2):
        if all(_remainder(candidate, divisor)
               for d in range(1, degree // 2 + 1)
               for divisor in range((1 << d) + 1, 2 << d, 2)):
            return candidate
    raise ArithmeticError("no irreducible polynomial found")


def _multiply(x, y, modulus):
    product = 0
    while y:
        if y & 1:
            product ^= x
        x <<= 1
        if x.bit_length() == modulus.bit_length():
            x ^= modulus
        y >>= 1
    return product


def _degree(k, tau):
    return _ceil_log2((k + 1) / tau)


def discrepancy_words(free, tau):
    """Stream masks on the free positions, with subcube discrepancy <= tau."""
    tau = Fraction(tau)
    if not 0 < tau <= 1:
        raise ValueError("discrepancy must lie in (0,1]")
    k = _natural(free).bit_count()
    degree = _degree(k, tau)
    if k <= 2 * degree:  # All words cost at most as much as all field pairs.
        word = 0
        while True:
            yield word
            if word == free:
                return
            word = (word - free) & free
    modulus = _modulus(degree)
    positions = tuple(_bits(free))
    for u in range(1 << degree):
        for v in range(1 << degree):
            word = 0
            for bit in positions:
                if v & 1:
                    word |= bit
                v = _multiply(v, u, modulus)
            yield word


class _Restart(Exception):
    pass


class _Knowledge:
    """A completed lookup always has a covering global prime in this pass."""

    def __init__(self, n, oracle):
        self.full = (1 << n) - 1
        self.oracle = oracle
        self.primes = []
        self.answers = {}
        self.corners = {}

    def ask(self, word):
        if word not in self.answers:
            label = self.oracle(word)
            if label not in (0, 1):
                raise ValueError("membership oracle must be binary")
            self.answers[word] = int(label)
        return self.answers[word]

    def look(self, word):
        for sign, row in self.primes:
            if not row & (~word if sign else word):
                return sign
        label = self.ask(word)
        row = word if label else self.full ^ word
        for bit in _bits(row):
            trial = row ^ bit
            if self.ask(trial if label else self.full ^ trial) == label:
                row = trial
        self.primes.append((label, row))
        raise _Restart

    def corner(self, word):
        if word not in self.corners:
            self.corners[word] = self.look(word)
        return self.corners[word]


def _sample_label(ones, free, tau, look):
    # A uniform scan already covers both endpoints of every edge.
    k = free.bit_count()
    if k > 2 * _degree(k, tau):
        for bit in _bits(free):
            for x in discrepancy_words(free ^ bit, tau):
                look(ones | x)
                look(ones | x | bit)
    votes = 0
    for x in discrepancy_words(free, tau):
        votes += 2 * look(ones | x) - 1
    return int(votes > 0)


def _packing_label(knowledge, ones, free, epsilon):
    """An optional direct certificate, useful on very long conjunctions."""
    probes = []
    for label in (0, 1):
        used, missed = 0, Fraction(1)
        adverse = ~(ones | free) if label else ones
        for sign, row in knowledge.primes:
            if sign != label or row & (adverse | used):
                continue
            # Disjoint free supports make these forcing events independent.
            used |= row & free
            missed *= 1 - Fraction(1, 1 << (row & free).bit_count())
            if missed <= epsilon / 2:
                return label
        if used:
            probes.append(ones | (used if not label else free ^ used))
    for x in probes:
        knowledge.look(x)  # Violates this sign's whole packing.
    return None


def _empty_label(knowledge, ones, free, epsilon, tau):
    low = knowledge.corner(ones)
    high = knowledge.corner(ones | free)
    if low == high:
        return low
    if low > high:
        raise ValueError("oracle decreases on a face")
    # On tiny faces the complete scan costs at most two corner-to-corner walks.
    k = free.bit_count()
    if epsilon is not None and 1 << k <= 2 * (k + 1):
        return _sample_label(ones, free, tau, knowledge.look)
    x = ones
    for bit in _bits(free):
        x |= bit
        if knowledge.look(x):
            break
    if epsilon is None:
        raise ValueError("changing edge on a face with no pivotal pair")
    label = _packing_label(knowledge, ones, free, epsilon)
    if label is not None:
        return label
    return _sample_label(ones, free, tau, knowledge.look)


def _learn(n, oracle, s, a, rounds, epsilon=None):
    knowledge = _Knowledge(n, oracle)
    weighted = epsilon is None
    d = 2 * a
    delta = Fraction(1, (2 if weighted else 4) * d * (1 << a))
    tau = limit = None
    if not weighted:
        tau = epsilon / (128 * s * s)
        limit = d * rounds + _ceil_log2(1 / tau)

    def step(ones, free, pairs, left, plan):
        nonlocal batches, states, leaves, depth, marked
        if isinstance(plan, int):
            height = n - free.bit_count()
            if not pairs or not left:
                leaves += 1
                depth = max(depth, height)
                if not pairs:
                    return _empty_label(knowledge, ones, free, epsilon, tau)
                if weighted:
                    raise ValueError("exact batch budget exhausted")
                marked += Fraction(1, 1 << height)
                return 0
            batch = best_batch(pairs, d, weighted=weighted, delta=delta)
            if batch.score * (1 << a) > batch.initial:
                raise ValueError("batch fails the promised reduction")
            batches += 1
            states += batch.states
            plan = batch.tree
            left -= 1

        bit, low, high = plan
        rest = free ^ bit
        # Erase just the tested position. Keep repeated residual identities.
        low_pairs = tuple((p, m & ~bit) for p, m in pairs if not p & bit)
        high_pairs = tuple((p & ~bit, m) for p, m in pairs if not m & bit)
        return (bit, (ones, rest, low_pairs, left, low),
                (ones | bit, rest, high_pairs, left, high))

    while True:
        batches = states = leaves = depth = 0
        marked = Fraction(0)
        pairs = pivots(knowledge.primes, limit)
        try:
            tree = _expand((0, knowledge.full, pairs, rounds, 0), step)
        except _Restart:
            if len(knowledge.primes) > s:
                raise ValueError("more primes than the promised leaves") from None
            continue
        return Learned(tree, tuple(knowledge.primes), len(knowledge.answers),
                       batches, states, leaves, depth, marked)


def learn_average(n, oracle, *, s, q, epsilon):
    """Learn to uniform error epsilon. A global read bound r can serve as q."""
    _natural(n)
    epsilon = Fraction(epsilon)
    if not _natural(s) or not _natural(q) or not 0 < epsilon < 1:
        raise ValueError("need positive s, q and 0 < epsilon < 1")
    a = _ceil_log2(4 * min(q, s))
    rounds = (_ceil_log2(4 * s * s / epsilon) + a - 1) // a
    return _learn(n, oracle, s, a, rounds, epsilon)


def learn_exact(n, oracle, *, D, b):
    """Learn exactly with depth bound D and at most b outside tests per pivot."""
    D = min(_natural(D), _natural(n))
    a = max(1, min(D, _natural(b) + 1))
    rounds = (4 * D + a) // a
    return _learn(n, oracle, 1 << D, a, rounds)
