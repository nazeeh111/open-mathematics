"""Tolerant uniform MQ learning with an unknown affine-coordinate backdoor."""

from fractions import Fraction
import math
import random

from degree_backdoor import _axes, _join, corrected_degree_oracle, derivative, localize
from depth_two import _points
from orbit_learner import Tree


def _buckets(n, m, rng):
    masks = [0]*m
    for i in range(n):
        masks[rng.randrange(m)] |= 1 << i
    return tuple(masks)


def _draw_trial(n, bins, pinned, rng):
    # With replacement. Equal bin indices still give two independent directions.
    a = bins[rng.randrange(len(bins))] & ~pinned
    b = bins[rng.randrange(len(bins))] & ~pinned
    return rng.getrandbits(n), (rng.getrandbits(n) & a, rng.getrandbits(n) & b), a | b


def _correct_cell(oracle, n, base, free, failure, rng):
    fixed = base & ~free
    def projected(x):
        return oracle(fixed | (x & free))
    # Projected uniform directions are independent and uniform on the free cube.
    correct = corrected_degree_oracle(projected, n, 3, failure, rng=rng)
    return lambda x: correct(x & free)


def _advance(oracle, n, bins, pinned, batch, rng):
    for _ in range(batch):
        base, directions, free = _draw_trial(n, bins, pinned, rng)
        if not derivative(oracle, base, directions):
            continue
        corrected = _correct_cell(oracle, n, base, free, 1/8, rng)
        if derivative(corrected, base, directions):
            _, axes = localize(corrected, base, directions)
            return rng.choice(axes)
        break
    return None


def _fit(oracle, n, pinned, leaves, samples, rng):
    axes = tuple(_axes(pinned))
    free = ((1 << n)-1) ^ pinned
    free_axes = tuple(_axes(free))
    branches = []
    for assignment in range(1 << len(axes)):
        ones = sum(axis for j,axis in enumerate(axes) if assignment >> j & 1)
        flips = [0]*len(free_axes)
        total = 0
        for x in _points(n, free, ones, samples, rng):
            y = oracle(x)
            for i,axis in enumerate(free_axes):
                flips[i] += oracle(x ^ axis) != y
            total += 1
        live = [axis for axis,change in zip(free_axes, flips) if 2*change > total]
        if len(live) > (2*leaves).bit_length()-1:
            branches.append(Tree(label=0))
            continue
        mask = sum(live)
        positive = total = 0
        for x in _points(n, free, ones, samples, rng):
            positive += oracle(x) ^ ((x & mask).bit_count() % 2)
            total += 1
        bias = int(2*positive > total)
        branches.append(_join(live, [Tree(label=bias ^ (word.bit_count() % 2))
                                     for word in range(1 << len(live))]))
    return _join(axes, branches)


def _candidates(oracle, n, leaves, k, trials, batch, fit_samples, rng):
    """Explicit internal budgets permit small reproducible component tests."""
    for _ in range(trials):
        bins = _buckets(n, max(1,k), rng)
        pinned = 0
        for step in range(k+1):
            yield _fit(oracle, n, pinned, leaves, fit_samples, rng)
            if step == k:
                break
            axis = _advance(oracle, n, bins, pinned, batch, rng)
            if axis is None:
                break
            pinned |= axis


def learn_color_backdoor(oracle, n, leaves, k, epsilon, noise, failure=1/3, *, rng=None):
    """Learn an s-leaf Boolean oracle close to an unknown k-to-affine target.

    The distance promise is noise <= epsilon/(2^18 max(1,k)^2). The return
    value is an explicit coordinate tree. Each candidate has <= 2^k * 2s
    leaves even when the oracle violates the structural promises.
    """
    if n < 0 or leaves < 1 or k < 0 or not 0 < epsilon <= 1 or not 0 < failure < 1:
        raise ValueError("invalid learning parameters")
    epsilon = Fraction(epsilon)
    m = max(1,k)
    if not 0 <= noise <= epsilon/((1 << 18)*m*m):
        raise ValueError("noise exceeds the tolerant affine guarantee")
    rng = random.Random() if rng is None else rng
    k = min(n, k)
    m = max(1,k)
    eta = epsilon/256
    trials = math.ceil(24**k * Fraction(math.log(4/failure))) if k else 1
    batch = math.ceil(4*m*m/eta)
    count = trials*(k+1)
    # Absolute tolerance 1/16 per edge probability or fitted bias.
    fit_samples = math.ceil(128*(math.log(8*count*(n+1)/failure) + k*math.log(2)))
    validation = math.ceil(32*math.log(8*count/failure)/epsilon**2)
    # Independent validation points may be shared by all candidates. Generation
    # does not use the validation outcomes or the current winning tree.
    held_out = [(x, oracle(x)) for x in _points(n, (1 << n)-1, 0, validation, rng)]
    best, best_error = None, len(held_out)+1
    for tree in _candidates(oracle, n, leaves, k, trials, batch, fit_samples, rng):
        error = sum(tree(x) != y for x,y in held_out)
        if error < best_error:
            best, best_error = tree, error
    return best


def learn_color_adaptive(oracle, n, leaves, k, epsilon, failure=1/3, *, rng=None):
    """Affine oracle inequality: no assumed noise bound is supplied by the caller."""
    if n < 0 or leaves < 1 or k < 0 or not 0 < epsilon <= 1 or not 0 < failure < 1:
        raise ValueError("invalid learning parameters")
    rng = random.Random() if rng is None else rng
    epsilon = Fraction(epsilon)
    scales = [epsilon/4]
    while scales[-1] < 1:
        scales.append(min(1, 2*scales[-1]))
    count = len(scales)+1
    checks = math.ceil(32*math.log(4*count/failure)/epsilon**2)
    sample = [(x,oracle(x)) for x in _points(n,(1<<n)-1,0,checks,rng)]
    best = Tree(label=0)
    score = sum(y for _,y in sample)
    for scale in scales:
        candidate = learn_color_backdoor(oracle,n,leaves,k,scale,0,failure/(2*count),rng=rng)
        mistakes = sum(candidate(x) != y for x,y in sample)
        if mistakes < score:
            best, score = candidate, mistakes
    return best
