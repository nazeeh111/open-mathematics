"""Uniform MQ fitting with a public expected-depth upper bound 2 + eta.

Training and selection use separate uniform draws. The exponential factor is
in max(1, eta/epsilon)^2. Integer inputs to the oracle encode Boolean vectors.
"""

from fractions import Fraction
import math
import random

from depth_two import _points, learn_near_two
from orbit_learner import Tree


def _estimate(n, free, ones, statistic, tolerance, failure, rng):
    # Every statistic is Bernoulli. Avoid allocating an unnecessarily large
    # sample budget when exhaustive enumeration is already cheaper.
    size = 1 << free.bit_count()
    if tolerance >= 1:
        return Fraction(0)
    failure = Fraction(failure)
    log_term = math.log(2 * failure.denominator) - math.log(failure.numerator)
    budget = min(size, math.ceil(Fraction(log_term) / (2*tolerance**2)))
    positive = sum(statistic(x) for x in _points(n, free, ones, budget, rng))
    return Fraction(positive, budget)


def _masks(mask):
    while mask:
        lowest = mask & -mask
        yield lowest
        mask ^= lowest


def _freeze(splits, labels):
    """Convert heap-indexed nodes into the shared immutable tree type."""
    built = {path: Tree(label=label) for path, label in labels.items()}
    for path in reversed(splits):
        built[path] = Tree(bit=splits[path], zero=built.pop(2*path),
                           one=built.pop(2*path + 1))
    return built[1]


def _fit_residual(oracle, n, free, ones, gamma, mean_bound, failure, rng):
    # Weights here are conditional on the initial residual cell.
    cells = {1: (free, ones, Fraction(1))}
    splits = {}
    bound = max(mean_bound, gamma)
    failure = Fraction(failure)
    while True:
        j = len(cells)
        # Summing failure/(2j^2) over all live iterations costs < failure.
        confidence = failure / (2*j*j * j*(n + 1))
        labels = {}
        estimated_error = 0
        for path, (available, pinned, weight) in cells.items():
            p = _estimate(n, available, pinned, oracle, gamma/8, confidence, rng)
            labels[path] = int(p > Fraction(1, 2))
            estimated_error += weight * min(p, 1-p)
        # Under the local promise the harmonic decrease exhausts the initial
        # potential before this cap. Without it, cap the candidate anyway.
        if estimated_error <= gamma/2 or math.log(j) > 1 + 64*(bound/gamma)**2:
            return _freeze(splits, labels)
        best = None
        tolerance = gamma**2 / (128*bound*j)
        for path, (available, pinned, weight) in cells.items():
            for mask in _masks(available):
                # Pair endpoints conditioned on x_i=0 to estimate flip
                # influence. Every undirected i-edge receives equal weight.
                def flipped(x):
                    return oracle(x) != oracle(x | mask)
                influence = _estimate(n, available ^ mask, pinned, flipped,
                                      tolerance/weight, confidence, rng)
                score = weight * influence
                if best is None or score > best[0]:
                    best = (score, path, mask)
        if best is None:
            return _freeze(splits, labels)
        _, path, mask = best
        available, pinned, weight = cells.pop(path)
        splits[path] = mask.bit_length() - 1
        cells[2*path] = (available ^ mask, pinned, weight/2)
        cells[2*path + 1] = (available ^ mask, pinned | mask, weight/2)


def _peel(oracle, n, epsilon, eta, failure, rng):
    free, ones, weight = (1 << n) - 1, 0, Fraction(1)
    steps = min(n, (math.ceil(8 / epsilon) - 1).bit_length())
    confidence = failure / (4 * max(1, n*steps))
    rules = []
    while len(rules) < steps:
        best = None
        for mask in _masks(free):
            for value in (0, 1):
                p = _estimate(n, free ^ mask, ones | mask*value, oracle,
                              epsilon/32, confidence, rng)
                candidate = (min(p, 1-p), mask, value, int(p > Fraction(1, 2)))
                if best is None or candidate < best:
                    best = candidate
        error, mask, value, label = best
        if error > epsilon/16:
            break
        rules.append((mask.bit_length()-1, value, label))
        free ^= mask
        ones |= mask*(1-value)
        weight /= 2
    if free == 0:
        tree = Tree(label=oracle(ones))
    elif weight <= epsilon/4:
        tree = Tree(label=0)
    else:
        tree = _fit_residual(oracle, n, free, ones, epsilon/(4*weight),
                             10*eta/weight, failure/2, rng)
    for bit, value, label in reversed(rules):
        leaf = Tree(label=label)
        zero, one = (tree, leaf) if value else (leaf, tree)
        tree = Tree(bit=bit, zero=zero, one=one)
    return tree


def learn_excess_depth(oracle, n, epsilon, eta, failure=1/3, *, rng=None):
    """Fit a tree given a witness with uniform expected query depth <= 2+eta."""
    if n < 0 or not 0 < epsilon <= 1 or eta < 0 or not 0 < failure < 1:
        raise ValueError("invalid learner parameters")
    epsilon, eta = Fraction(epsilon), Fraction(eta)
    rng = random.Random() if rng is None else rng
    # Run the first candidate at half tolerance to reserve final selection error.
    chains = learn_near_two(oracle, n, epsilon/2, failure/3, rng=rng)
    peeled = _peel(oracle, n, epsilon, eta, failure/3, rng)
    candidates = [chains, peeled]
    budget = math.ceil(math.log(12 / failure) / (2*(epsilon/8)**2))
    mistakes = [0, 0]
    for x in _points(n, (1 << n)-1, 0, budget, rng):
        y = oracle(x)
        for i, tree in enumerate(candidates):
            mistakes[i] += tree(x) != y
    return candidates[int(mistakes[1] < mistakes[0])]
