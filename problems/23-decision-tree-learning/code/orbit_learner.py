"""Uniform membership-query learner over a supplied mixed orbit partition."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
import math
import random


@dataclass(frozen=True)
class Partition:
    parity: tuple = ()
    symmetric: tuple = ()

    def groups(self):
        return self.parity + self.symmetric

    def validate(self, n):
        groups = self.groups()
        if any(not group for group in groups):
            raise ValueError("empty block")
        if sorted(bit for group in groups for bit in group) != list(range(n)):
            raise ValueError("blocks must partition coordinates 0 through n-1")


@dataclass(frozen=True)
class Tree:
    label: int = 0
    bit: int = -1
    zero: object = None
    one: object = None

    def __call__(self, x):
        node = self
        while node.bit >= 0:
            node = node.one if x >> node.bit & 1 else node.zero
        return node.label

    def leaves(self):
        return 1 if self.bit < 0 else self.zero.leaves() + self.one.leaves()


def state_count(partition):
    return 3**len(partition.parity) * math.prod(
        (len(group) + 1) * (len(group) + 2) // 2
        for group in partition.symmetric
    )


def _sample_state(state, split, groups, rng):
    point = 0
    for index, (group, block) in enumerate(zip(groups, state)):
        if index < split:
            bits = rng.getrandbits(len(group))
            if block >= 0 and bits.bit_count() % 2 != block:
                bits ^= 1
        else:
            seen, ones = block
            total = ones + rng.getrandbits(len(group) - seen).bit_count()
            bits = 0
            for position in rng.sample(range(len(group)), total):
                bits |= 1 << position
        for position, bit in enumerate(group):
            point |= ((bits >> position) & 1) << bit
    return point


def _exact_probability(n, oracle, state, split, groups):
    probability = Fraction(0)
    for point in range(1 << n):
        if oracle(point) != 1:
            continue
        weight = Fraction(1, 1 << n)
        for index, (group, block) in enumerate(zip(groups, state)):
            total = sum(point >> bit & 1 for bit in group)
            if index < split:
                if block < 0:
                    continue
                if total % 2 != block:
                    weight = 0
                    break
                weight *= 2
            else:
                seen, ones = block
                remaining = total - ones
                if not 0 <= remaining <= len(group) - seen:
                    weight = 0
                    break
                weight *= Fraction(
                    (1 << seen) * math.comb(len(group) - seen, remaining),
                    math.comb(len(group), total),
                )
        probability += weight
    return probability


def learn(n, oracle, partition, epsilon, size, failure=0.05, rng=None, *, exact=False):
    """Optimize estimated smoothed error plus epsilon/(4*size) times leaf count.

    Oracle labels must be -1 or +1. In randomized mode there are at most
    state_count(partition) mean estimates, each with absolute probability
    error at most epsilon/8 simultaneously with probability 1-failure.
    With R=state_count(partition), the per-state sample budget is
    ceil(log(2*R/failure)/(2*(epsilon/8)**2)). The returned tree always
    has at most floor(4*size/epsilon) leaves. Runtime is polynomial in
    n, R, the sample budget, and the output cap.

    Exact mode enumerates the truth table and is for finite checks.
    """
    if size < 1 or not 0 < epsilon <= 1 or not 0 < failure < 1:
        raise ValueError("invalid budget, accuracy, or confidence")
    partition.validate(n)
    rng = random.Random() if rng is None else rng
    groups = partition.groups()
    split = len(partition.parity)
    initial = (-1,) * split + ((0, 0),) * len(partition.symmetric)
    penalty = Fraction(epsilon) / (4 * size)
    cap = math.floor(1 / penalty)
    samples = 0 if exact else math.ceil(
        (math.log(2 / failure) + math.log(state_count(partition))) / (2 * (epsilon / 8)**2)
    )

    def children(state, index):
        block = state[index]
        if index < split:
            return tuple(state[:index] + (value,) + state[index+1:] for value in (0, 1))
        seen, ones = block
        return tuple(
            state[:index] + ((seen + 1, ones + bit),) + state[index+1:]
            for bit in (0, 1)
        )

    @cache
    def solve(state, depth):
        if exact:
            p = _exact_probability(n, oracle, state, split, groups)
        else:
            positives = sum(
                oracle(_sample_state(state, split, groups, rng)) == 1
                for _ in range(samples)
            )
            p = Fraction(positives, samples)
        best = (min(p, 1 - p) + penalty * (1 << depth), 1, -1, 1 if p >= Fraction(1, 2) else -1)
        for index, (group, block) in enumerate(zip(groups, state)):
            if index < split:
                if block >= 0:
                    continue
                increment = len(group)
            else:
                if block[0] == len(group):
                    continue
                increment = 1
            if (1 << (depth + increment)) > cap:
                # If the current penalty is at most 1/2, stopping costs
                # at most 1 and this split costs more than 1. Otherwise
                # even doubling the penalty outweighs the best possible
                # improvement in classification error.
                continue
            left, right = children(state, index)
            a = solve(left, depth + increment)
            b = solve(right, depth + increment)
            options = ((a[0] + b[0]) / 2, (a[1] + b[1]) * (1 << (increment - 1)), index, 0)
            if options[:2] < best[:2]:
                best = options
        return best

    result = solve(initial, 0)
    if result[1] > cap:
        raise AssertionError("estimated objective exceeded the constant-tree bound")

    def build(state, depth):
        _, _, index, label = solve(state, depth)
        if index == -1:
            return Tree(label=label)
        zero, one = children(state, index)
        group = groups[index]
        if index >= split:
            return Tree(bit=group[state[index][0]],
                        zero=build(zero, depth + 1), one=build(one, depth + 1))

        def expand(position, parity):
            if position == len(group):
                return build(one if parity else zero, depth + len(group))
            return Tree(bit=group[position], zero=expand(position + 1, parity),
                        one=expand(position + 1, parity ^ 1))

        return expand(0, 0)

    return build(initial, 0)


def discover(n, oracle, cutoff, tolerance, failure=0.05, rng=None):
    """Discover parity classes and connected components of observed good swaps.

    A cutoff of None minimizes state_count over all cutoffs in [2, n+1],
    also allowing the empty partition when n=0. With probability at least
    1-failure, each accepted swap edge or flip-signature pair has defect
    at most tolerance. A connected pair can accumulate defect along a path.
    """
    if not 0 < tolerance <= 1 or not 0 < failure < 1:
        raise ValueError("invalid tolerance or confidence")
    if n < 0 or (cutoff is not None and not 2 <= cutoff <= max(2, n + 1)):
        raise ValueError("invalid dimension or cutoff")
    rng = random.Random() if rng is None else rng
    tests = max(1, n * (n - 1))
    samples = math.ceil(math.log(tests / failure) / tolerance)
    rows = [rng.getrandbits(n) for _ in range(samples)]
    labels = tuple(oracle(x) for x in rows)
    signatures = {}
    for bit in range(n):
        signature = tuple(oracle(x ^ (1 << bit)) for x in rows)
        signatures.setdefault(signature, []).append(bit)

    adjacent = [set() for _ in range(n)]
    for bit in range(n):
        for other in range(bit):
            if all(oracle(x ^ ((1 << bit) | (1 << other))) == label
                   for x, label in zip(rows, labels) if (x >> bit ^ x >> other) & 1):
                adjacent[bit].add(other)
                adjacent[other].add(bit)

    def build_partition(minimum):
        parity = tuple(tuple(bits) for bits in signatures.values() if len(bits) >= minimum)
        remaining = set(range(n)) - {bit for group in parity for bit in group}
        symmetric = []
        while remaining:
            component = [min(remaining)]
            remaining.remove(component[0])
            for bit in component:
                neighbors = adjacent[bit] & remaining
                component.extend(sorted(neighbors))
                remaining.difference_update(neighbors)
            symmetric.append(tuple(sorted(component)))
        return Partition(parity, tuple(symmetric))

    if cutoff is not None:
        return build_partition(cutoff)
    return min((build_partition(t) for t in range(2, max(2, n + 1) + 1)), key=state_count)


def learn_from_queries(n, oracle, epsilon, size, failure=1 / 3, rng=None):
    """Discover a minimum-state cutoff and return its ordinary tree.

    The discovery and learning confidence budgets each use half of failure.
    """
    if n < 0 or size < 1 or not 0 < epsilon <= 1 or not 0 < failure < 1:
        raise ValueError("invalid dimension, budget, accuracy, or confidence")
    rng = random.Random() if rng is None else rng
    tolerance = epsilon / (16 * (2 * n**2 + n + 1))
    partition = discover(n, oracle, None, tolerance, failure / 2, rng)
    return learn(n, oracle, partition, epsilon, size, failure / 2, rng)
