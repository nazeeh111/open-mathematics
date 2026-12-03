"""Uniform membership-query chain fitting and the all-ones guard reduction."""

from fractions import Fraction
import math
import random

from orbit_learner import Tree


def _points(n, free, ones, budget, rng):
    """Enumerate if cheaper, otherwise draw i.i.d. on this subcube."""
    if (1 << free.bit_count()) <= budget:
        subset = free
        while True:
            yield ones | subset
            if subset == 0:
                return
            subset = (subset - 1) & free
    else:
        for _ in range(budget):
            yield ones | (rng.getrandbits(n) & free)


def _chain(oracle, n, free, ones, steps, budget, rng):
    rules = []
    for _ in range(steps):
        if not free:
            break
        best = None
        remaining = free
        while remaining:
            mask = remaining & -remaining
            remaining ^= mask
            for value in (0, 1):
                positive = total = 0
                for x in _points(n, free ^ mask, ones | value * mask, budget, rng):
                    positive += oracle(x)
                    total += 1
                label = int(2 * positive > total)
                mistakes = total - positive if label else positive
                candidate = (mistakes, mask, value, label)
                if best is None or candidate < best:
                    best = candidate
        # All candidates at this step have equal denominators.
        _, mask, value, label = best
        rules.append((mask.bit_length() - 1, value, label))
        free ^= mask
        ones |= (1 - value) * mask
    result = Tree(label=oracle(ones) if not free else 0)
    for bit, value, label in reversed(rules):
        leaf = Tree(label=label)
        zero, one = (result, leaf) if value else (leaf, result)
        result = Tree(bit=bit, zero=zero, one=one)
    return result


def learn_near_two(oracle, n, epsilon, failure=1/3, *, rng=None):
    """Return a tree. The error guarantee assumes witness mean depth <= 2+epsilon/32."""
    if n < 0 or not 0 < epsilon <= 1 or not 0 < failure < 1:
        raise ValueError("invalid learner parameters")
    if n == 0:
        return Tree(label=oracle(0))
    rng = random.Random() if rng is None else rng
    # Exact ceiling of log2(4/epsilon), including dyadic endpoints.
    ratio = 4 / Fraction(epsilon)
    steps = min(n, (math.ceil(ratio) - 1).bit_length())
    events = (1 + 2 * n) * 2 * n * steps
    budget = math.ceil(math.log(4 * events / failure) / (2 * (epsilon / 32)**2))
    all_bits = (1 << n) - 1
    candidates = [_chain(oracle, n, all_bits, 0, steps, budget, rng)]
    for bit in range(n):
        mask = 1 << bit
        branches = [_chain(oracle, n, all_bits ^ mask, ones, steps, budget, rng)
                    for ones in (0, mask)]
        candidates.append(Tree(bit=bit, zero=branches[0], one=branches[1]))
    validation = math.ceil(math.log(4 * len(candidates) / failure) /
                           (2 * (epsilon / 8)**2))
    mistakes = [0] * len(candidates)
    for x in _points(n, all_bits, 0, validation, rng):
        label = oracle(x)
        for i, tree in enumerate(candidates):
            mistakes[i] += tree(x) != label
    return candidates[min(range(len(candidates)), key=mistakes.__getitem__)]


def guard_count(n, exponent):
    """Choose m with n/2^m <= (n+m)^(-exponent)."""
    if n < 1 or not isinstance(exponent, int) or exponent < 1:
        raise ValueError("positive dimension and positive integer exponent required")
    m = 0
    while 1 << m < n * (n + m)**exponent:
        m += 1
    return m


def guarded_oracle(oracle, n, guards):
    """Put the payload in the low n bits, enabled when all guard bits are one."""
    low = (1 << n) - 1
    enabled = (1 << guards) - 1
    return lambda x: oracle(x & low) if x >> n == enabled else 0


def decode_guards(tree, n, high_assignment=-1):
    """Fix bits n and above from high_assignment (default all ones)."""
    nodes = [(tree, False)]
    built = []
    while nodes:
        node, visited = nodes.pop()
        if node.bit < 0:
            built.append(node)
        elif node.bit >= n:
            value = (high_assignment >> (node.bit - n)) & 1
            nodes.append((node.one if value else node.zero, False))
        elif visited:
            one, zero = built.pop(), built.pop()
            built.append(Tree(bit=node.bit, zero=zero, one=one))
        else:
            nodes.extend(((node, True), (node.one, False), (node.zero, False)))
    return built.pop()
