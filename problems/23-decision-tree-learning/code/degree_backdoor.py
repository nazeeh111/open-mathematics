"""Uniform MQ learner with an unknown coordinate backdoor to bounded F2 degree."""

from fractions import Fraction
from itertools import combinations
import math
import random

from orbit_learner import Tree


def derivative(oracle, base, directions):
    """Boolean XOR derivative, visiting the 2^j vertices in Gray order."""
    value = oracle(base)
    for step in range(1, 1 << len(directions)):
        base ^= directions[(step & -step).bit_length()-1]
        value ^= oracle(base)
    return value


def localize(oracle, base, directions):
    """Preserve a supplied nonzero derivative while replacing directions by axes."""
    directions = list(directions)
    if not derivative(oracle, base, directions):
        raise ValueError("expected a nonzero derivative")
    for i, original in enumerate(directions):
        mask = original
        while mask & (mask-1):
            low = (mask & -mask).bit_length()-1
            boundary = (low + mask.bit_length())//2
            lower = mask & ((1 << boundary)-1)
            directions[i] = lower
            if derivative(oracle, base, directions):
                mask = lower
            else:
                base ^= lower
                mask ^= lower
                directions[i] = mask
    return base, tuple(directions)


def _assignments(mask, ones):
    subset = mask
    while True:
        yield ones | subset
        if subset == 0:
            return
        subset = (subset-1) & mask


def _axes(mask):
    while mask:
        axis = mask & -mask
        yield axis
        mask ^= axis


def _find(oracle, n, base_free, ones, direction_free, order, trials, rng, exact_small):
    if direction_free.bit_count() < order:
        return None
    # A coordinate witness suffices. Its base bits on those axes can be zero.
    if exact_small and base_free.bit_count() <= 10:
        exact_tests = (math.comb(direction_free.bit_count(), order) <<
                       (base_free.bit_count()-order))
        if exact_tests <= trials:
            for axes in combinations(_axes(direction_free), order):
                for base in _assignments(base_free ^ sum(axes), ones):
                    if derivative(oracle, base, axes):
                        return base, axes
            return None
    for _ in range(trials):
        base = ones | (rng.getrandbits(n) & base_free)
        directions = tuple(rng.getrandbits(n) & direction_free for _ in range(order))
        if all(directions) and derivative(oracle, base, directions):
            return localize(oracle, base, directions)
    return None


def _join(axes, trees):
    """Child index j uses bit i of j for the i-th listed axis."""
    for axis in axes:
        trees = [Tree(bit=axis.bit_length()-1, zero=trees[i], one=trees[i+1])
                 for i in range(0, len(trees), 2)]
    return trees[0]


def _affine(oracle, free, ones, leaves):
    bias = oracle(ones)
    axes = [axis for axis in _axes(free) if oracle(ones | axis) != bias]
    if len(axes) > leaves.bit_length()-1:
        return Tree(label=bias)
    return _join(axes, [Tree(label=bias ^ (j.bit_count() % 2))
                        for j in range(1 << len(axes))])


def find_degree_backdoor(oracle, n, k, r, failure=1/3, *, rng=None, exact_small=True):
    """Search for a set of at most k axes whose every restriction has degree <= r.

    With the degree-backdoor promise, failure bounds the probability of a
    false absence report from any derivative test. Without the promise the
    bounded search may return None or an uncertified coordinate mask.
    """
    if n < 0 or k < 0 or r < 0 or not 0 < failure < 1:
        raise ValueError("invalid search parameters")
    k, r = min(k, n), min(r, n)
    rng = random.Random() if rng is None else rng
    cube = (1 << n)-1
    # Geometric sum 1+(r+1)+...+(r+1)^k, including the unary case.
    nodes = k+1 if r == 0 else ((r+1)**(k+1)-1)//r
    trials = math.ceil((1 << (k+r)) * Fraction(math.log(nodes) - math.log(failure)))
    pending = [0]
    while pending:
        pinned = pending.pop()
        witness = _find(oracle, n, cube, 0, cube ^ pinned, r+1, trials, rng, exact_small)
        if witness is None:
            return pinned
        if pinned.bit_count() < k:
            # Every valid backdoor must hit the localized derivative axes.
            pending.extend(pinned | axis for axis in reversed(witness[1]))
    return None


def learn_degree_backdoor(oracle, n, leaves, k, r, epsilon, failure=1/3, *,
                          rng=None, exact_small=True, affine_shortcut=True):
    """Return an explicit tree for a bit-valued MQ target with the stated promises.

    Some <= k coordinates make every fiber degree <= r; leaves bounds the
    original tree size. Uniform-error guarantee uses no supplied backdoor.
    Off promise all searches and output sizes retain their deterministic caps.
    """
    if (n < 0 or leaves < 1 or k < 0 or r < 0 or not 0 < epsilon <= 1 or
            not 0 < failure < 1):
        raise ValueError("invalid learner parameters")
    k, r = min(k, n), min(r, n)
    rng = random.Random() if rng is None else rng
    cube = (1 << n)-1
    epsilon = Fraction(epsilon)
    rounds = (math.ceil(4*leaves/epsilon)-1).bit_length()
    pinned = find_degree_backdoor(oracle, n, k, r, failure/2, rng=rng, exact_small=exact_small)
    if pinned is None:
        return Tree(label=oracle(0))
    log_inverse = -math.log(failure)
    local_log = (math.log(2*max(1, r)*(rounds+1)) + log_inverse +
                 min(n, pinned.bit_count()+r*rounds)*math.log(2))
    local_trials = math.ceil((1 << r) * Fraction(local_log))
    pinned_axes = tuple(_axes(pinned))
    # Stack actions visit children in descending assignment order, then reverse
    # that block of results for _join, which expects ascending assignments.
    work = [('fit', cube, 0, rounds, pinned_axes)]
    built = []
    while work:
        op, free, ones, left, axes = work.pop()
        if op == 'join':
            count = 1 << len(axes)
            tree = _join(axes, list(reversed(built[-count:])))
            del built[-count:]
            built.append(tree)
            continue
        if not axes:
            if r == 1 and affine_shortcut:
                built.append(_affine(oracle, free, ones, leaves))
                continue
            if not left or not free or r == 0:
                built.append(Tree(label=oracle(ones)))
                continue
            for order in range(min(r, free.bit_count()), 0, -1):
                witness = _find(oracle, n, free, ones, free, order, local_trials,
                                rng, exact_small)
                if witness is not None:
                    axes = tuple(sorted(witness[1]))
                    break
            if not axes:
                built.append(Tree(label=oracle(ones)))
                continue
            left -= 1
        split = sum(axes)
        work.append(('join', 0, 0, 0, axes))
        for subset in reversed(tuple(_assignments(split, ones))):
            work.append(('fit', free ^ split, subset, left, ()))
    return built.pop()


def corrected_degree_oracle(oracle, n, degree, failure, *, rng=None):
    """Locally correct a degree-d Boolean polynomial under noise <= 2^(-d-3).

    Cache each voted bit. Across adaptively requested distinct points, the
    probability of any incorrect cached bit is less than failure.
    """
    if n < 0 or degree < 0 or not 0 < failure < 1:
        raise ValueError("invalid correction parameters")
    rng = random.Random() if rng is None else rng
    corrected = {}

    def read(point):
        if point in corrected:
            return corrected[point]
        i = len(corrected) + 1
        # The error probability for this fresh point is <= failure/(2*i^2).
        repeats = math.ceil(8*(math.log(2) + 2*math.log(i) - math.log(failure)))
        positive = 0
        for _ in range(repeats):
            directions = [rng.getrandbits(n) for _ in range(degree+1)]
            corner = point
            prediction = 0
            for step in range(1, 1 << (degree+1)):
                corner ^= directions[(step & -step).bit_length()-1]
                prediction ^= oracle(corner)
            positive += prediction
        corrected[point] = int(2*positive > repeats)
        return corrected[point]

    return read


def learn_close_degree_backdoor(oracle, n, leaves, k, r, epsilon, noise, failure=1/3,
                                *, rng=None, exact_small=True):
    """Learn an s-leaf f within noise of a hidden exact backdoor target g.

    The comparator g need not have an s-leaf representation. Consequently
    all residual degrees, including one, use capped monomial splitting.
    """
    if n < 0 or leaves < 1 or k < 0 or r < 0 or not 0 < epsilon <= 1 or not 0 < failure < 1:
        raise ValueError("invalid learner parameters")
    epsilon, noise = Fraction(epsilon), Fraction(noise)
    limit = min(Fraction(1, 1 << (k+r+3)), epsilon/(2*((1 << r)+1)))
    if not 0 <= noise <= limit:
        raise ValueError("noise exceeds the robust guarantee")
    rng = random.Random() if rng is None else rng
    corrected = corrected_degree_oracle(oracle, n, k+r, failure/2, rng=rng)
    # Even if a vote errs, the cache gives a single, consistent Boolean
    # function. Thus telescoping localization always retains its witness.
    return learn_degree_backdoor(corrected, n, leaves, k, r, epsilon, failure/2,
                                 rng=rng, exact_small=exact_small, affine_shortcut=False)
