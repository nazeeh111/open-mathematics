"""Exact finite checks for the single and multiple pair lower bounds."""

from fractions import Fraction as Q
from functools import cache
from itertools import product


def check_block(width, terms):
    """Probe full conjunctions. The six-bit example has six singleton terms."""
    size = 1 << width
    p = Q(size - 1, size)**terms
    states = {}
    for pattern in product(range(-1, size), repeat=terms):
        free = pattern.count(-1)
        costs, failures = [], 0
        for word in product(range(size), repeat=free):
            if size - 1 in pattern:
                costs.append(0)
            elif size - 1 in word:
                costs.append(1 + word.index(size - 1))
            else:
                costs.append(free)
                failures += 1
        q = Q(failures, len(costs))
        weight = Q(sum(costs), len(costs))
        assert q * (1 - q) >= p * weight / size
        assert weight == (size * (1 - q) if q else 0)
        states[pattern] = weight
    moves = 0
    for pattern, weight in states.items():
        for i, value in enumerate(pattern):
            if value != -1:
                continue
            children = [pattern[:i] + (x,) + pattern[i + 1:] for x in range(size)]
            assert weight - sum(states[c] for c in children) / size == bool(weight)
            moves += 1
    print(f"Blocks  width {width}, {terms} terms, {len(states)} states, {moves} probes")


def check_binomial():
    """Direct integer sums of every mass, without tail approximations."""
    previous = 0
    for a in range(16, 33):
        length = 64 * a
        denominator = 64**length
        mass = 63**length
        total = deviation = center = 0
        for j in range(length + 1):
            total += mass
            deviation += abs(j - a) * mass
            if j == a:
                center = mass
            mass, remainder = divmod(mass * (length - j), 63 * (j + 1))
            assert not remainder
        assert total == denominator
        assert deviation * 64 == 2 * 63 * a * center
        squared = Q(deviation**2 * 64, 63 * a * denominator**2)
        assert squared > previous and squared > Q(79, 100)**2
        previous = squared
    assert Q(4, 7) < Q(76, 100)**2
    assert Q(9, 40000) / 4 > Q(1, 32768)
    print("Binomial  all mass and deviation terms for 16 through 32 expected failures")


def check_dictionary_pairs(width, terms, groups, cutoff):
    """Use a one-bit sibling. The prime count argument allows any cutoff."""
    n = width * terms * groups
    core = (1 << n) - 1
    all_bits = [1 << i for i in range(n + 3)]
    full = sum(all_bits)
    alpha, beta, data = all_bits[-3:]
    blocks = [[((1 << width) - 1) << (width * (terms * i + j))
               for j in range(terms)] for i in range(groups)]

    def target(x):
        if x & alpha:
            return bool(x & (beta | data))
        return bool(x & beta) and sum(
            all(x & t != t for t in block) for block in blocks) < cutoff

    table = [target(x) for x in range(full + 1)]
    pos, neg = [], []
    for x, y in enumerate(table):
        if y and all(not table[x ^ i] for i in all_bits if x & i):
            pos.append(x)
        if not y and all(table[x | i] for i in all_bits if not x & i):
            neg.append(full ^ x)
    positive = width * (groups - cutoff + 1)
    negative = terms * cutoff
    assert {(p & core).bit_count() for p in pos} == {0, positive}
    assert {(z & core).bit_count() for z in neg} == {0, negative}
    coverage = [((p | z) & core).bit_count() for p in pos for z in neg
                if (p & z).bit_count() == 1]
    assert max(coverage) == positive + negative - 1
    print(f"Prime pairs  {n + 3} bits, {len(coverage)} pairs, maximum coverage {max(coverage)}")


def check_depth_optimization():
    """Optimize prediction and explained variance separately on four pairs."""
    blocks = [3, 12, 48, 192]
    p = Q(1, 4)
    variance = 4 * p * (1 - p)
    scores = [sum(not (g & x) for g in blocks) - 1 for x in range(256)]
    mean_absolute = Q(sum(map(abs, scores)), 256)

    @cache
    def optima(words, available, depth):
        positives = sum(scores[x] < 0 for x in words)
        error = min(positives, len(words) - positives)
        explained = Q(sum(scores[x] for x in words)**2, len(words))
        if depth:
            for i in available:
                left = tuple(j for j in available if j != i)
                lo = optima(tuple(x for x in words if not x & i), left, depth - 1)
                hi = optima(tuple(x for x in words if x & i), left, depth - 1)
                error = min(error, lo[0] + hi[0])
                explained = max(explained, lo[1] + hi[1])
        return error, explained

    for d in range(9):
        errors, total = optima(tuple(range(256)), tuple(1 << i for i in range(8)), d)
        explained, loss = total / 256, 4 * variance * Q(errors, 256)
        assert explained <= p * d / 2
        gap = mean_absolute**2 - explained - loss
        assert gap <= 0 or gap**2 <= 4 * explained * loss
    assert errors == 0 and explained == variance
    print(f"Depth  9 budgets, {optima.cache_info().currsize} states optimized for both criteria")


def check_multiple_pairs():
    for c in [1, 2, 4]:
        w = 1
        while (1 << w) < 64 * c * w:
            w += 1
        t = 1 << w
        assert t * (t - 1)**(w * t) <= t**(w * t)
        assert 2 * c * w <= Q(t, 32)
        assert Q(1, 16) / (1 - Q(1, t)) <= Q(1, 8)
    print("Multiple pairs  exact probability and coverage inequalities for 1, 2 and 4 pairs")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_block(1, 6)
    check_block(2, 3)
    check_binomial()
    check_dictionary_pairs(1, 2, 4, 2)
    check_dictionary_pairs(2, 2, 3, 2)
    check_depth_optimization()
    check_multiple_pairs()
