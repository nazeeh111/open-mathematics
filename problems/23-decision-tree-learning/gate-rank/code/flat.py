"""Size-preserving learners for global symmetry classes.

learn uses a deterministic nonadaptive batch and accepts arbitrary Boolean
targets. The smaller adaptive variant learn_monotone uses increasing targets
and discovers exact classes, even on extremely rare inputs.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, factorial, prod

from orbits import recover
from trees import bits, ceil_log, demand, unfold


def remainder(a, b):
    """Remainder of two binary polynomials, low-degree coefficient first."""
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def irreducible(m):
    demand(m >= 1, 'positive extension degree expected')
    for p in range((1 << m)+1, 2 << m, 2):
        if all(remainder(p, d) != 0 for d in range(2, 2 << (m//2))):
            return p
    raise ValueError('missing irreducible polynomial')


def multiply(a, b, p):
    y = 0
    while b:
        if b & 1:
            y ^= a
        b >>= 1
        a <<= 1
    return remainder(y, p)


def ensemble(n, m):
    """Alon, Goldreich, Håstad and Peralta, construction 3. Keep multiplicities."""
    p = irreducible(m)
    for y in range(1 << m):
        coeff = []
        z = 1
        for _ in range(n):
            coeff.append(z)
            z = multiply(z, y, p)
        for x in range(1 << m):
            yield sum(((x & v).bit_count() & 1) << j for j, v in enumerate(coeff))


def design(n, size, eps):
    m = max(1, ceil_log(64*n**3*size**2/eps))
    return range(1 << n) if 2*m >= n else ensemble(n, m)


def exchange(n, eps, words, ask):
    """A minimum-weight forest for each successive edge count.

    Read all swap results before selecting the forest. Duplicate requests
    can be avoided without looking at labels.
    """
    flags = tuple(bits((1 << n)-1))
    rows = Counter(words)
    labels = {x: int(ask(x)) for x in rows}
    mass = sum(rows.values())
    edges = []
    for i, j in combinations(flags, 2):
        diff = 0
        for x, count in rows.items():
            if bool(x & i) != bool(x & j):
                y = x ^ i ^ j
                if y not in labels:
                    labels[y] = int(ask(y))
                if labels[x] != labels[y]:
                    diff += count
        edges.append((diff, i, j))
    groups = list(flags)
    total = 0
    for w, i, j in sorted(edges):
        if 32*n*(total+w) > eps*mass:
            break
        a = next(k for k, g in enumerate(groups) if g & i)
        b = next(k for k, g in enumerate(groups) if g & j)
        if a != b:
            groups[a] |= groups[b]
            groups.pop(b)
            total += w
    histogram = Counter()
    for x, count in rows.items():
        histogram[tuple((x & g).bit_count() for g in groups), labels[x]] += count
    return tuple(groups), histogram, total, len(labels)


def step(state, j, b):
    a, z = state[j]
    return state[:j] + ((a+b, z+1-b),) + state[j+1:]


def layers(groups, d):
    start = ((0, 0),)*len(groups)
    levels = [{start}]
    for _ in range(d):
        levels.append({step(v, j, b) for v in levels[-1] for j, g in enumerate(groups)
                       if sum(v[j]) < g.bit_count() for b in (0, 1)})
    return start, levels


def expand(groups, choices, initial):
    slots = tuple(tuple(bits(g)) for g in groups)

    def probe(key):
        action = choices[key]
        if isinstance(action, int):
            return action
        state, _ = key
        j, a, b = action
        i = slots[j][sum(state[j])]
        return i, (step(state, j, 0), a), (step(state, j, 1), b)
    return unfold(initial, probe)


def fit(groups, histogram, depth, size, stats):
    """Minimize permutation-averaged loss on rows aggregated by one counts."""
    widths = tuple(g.bit_count() for g in groups)
    start, levels = layers(groups, depth)
    choices = {}
    best = {}

    def leaf(state):
        loss = [0, 0]
        for (word, label), multiplicity in histogram.items():
            weight = multiplicity
            for m, k, (a, b) in zip(widths, word, state):
                if a > k or b > m-k:
                    weight = 0
                    break
                # The number of permutations meeting the specified pins.
                weight *= comb(m-a-b, k-a)*factorial(k)*factorial(m-k)
            loss[1-label] += weight
        return (loss[0], 0) if loss[0] <= loss[1] else (loss[1], 1)

    for level in reversed(levels):
        for state in sorted(level):
            const = leaf(state)
            for budget in range(1, size+1):
                val, move = const
                if val and budget > 1 and level is not levels[-1]:
                    for j, m in enumerate(widths):
                        if sum(state[j]) == m:
                            continue
                        x, y = step(state, j, 0), step(state, j, 1)
                        for a in range(1, budget):
                            candidate = best[x, a] + best[y, budget-a]
                            if candidate < val:
                                val, move = candidate, (j, a, budget-a)
                best[state, budget], choices[state, budget] = val, move
    if stats is not None:
        normal = sum(histogram.values()) * prod(factorial(m) for m in widths)
        stats.update(states=sum(map(len, levels)), loss=str(Fraction(best[start, size], normal)))
    return expand(groups, choices, (start, size))


def learn(n, size, epsilon, ask, *, stats=None):
    """Arbitrary Boolean function with at most size leaves. Nonadaptive."""
    demand(n >= 0 and size >= 1 and 0 < epsilon < 1, 'invalid parameters')
    if not n or size == 1:
        return int(ask(0))
    eps = Fraction(epsilon)
    depth = min(n, ceil_log(4*size/eps))
    words = design(n, size, eps)
    groups, histogram, weight, calls = exchange(n, eps, words, ask)
    if stats is not None:
        stats.update(groups=len(groups), spent=str(Fraction(weight, sum(histogram.values()))),
                     calls=calls, cap=depth)
    return fit(groups, histogram, depth, size, stats)


def learn_monotone(n, size, epsilon, ask, *, stats=None):
    """Increasing target. Minimize leaves needed for exactness before the cap."""
    demand(n >= 0 and size >= 1 and 0 < epsilon < 1, 'invalid parameters')
    if not n or size == 1:
        return int(ask(0))
    d = min(n, ceil_log(size/Fraction(epsilon)))
    oracle = cache(ask)
    for trial in range(1, n+1):
        h = recover(n, size, trial, oracle)
        if h is not None:
            break
    else:
        raise ValueError('recovery failed on promised target')
    groups = h.groups
    start, levels = layers(groups, d)
    widths = tuple(g.bit_count() for g in groups)
    pos = set(tuple((p & g).bit_count() for g in groups) for p in h.pos)
    choices = {}
    lengths = {}

    def label(counts):
        return int(any(all(x >= y for x, y in zip(counts, p)) for p in pos))

    for level in reversed(levels):
        for state in sorted(level):
            lo = label(tuple(a for a, _ in state))
            hi = label(tuple(m-b for m, (_, b) in zip(widths, state)))
            if lo == hi or level is levels[-1]:
                lengths[state], choices[state, 0] = 1, lo
            else:
                length, i = min((lengths[step(state, j, 0)] + lengths[step(state, j, 1)], j)
                                for j, m in enumerate(widths) if sum(state[j]) < m)
                lengths[state], choices[state, 0] = length, (i, 0, 0)
    demand(lengths[start] <= size, 'supplied size too small')
    if stats is not None:
        stats.update(classes=trial, cap=d, states=len(lengths), calls=oracle.cache_info().misses)
    return expand(groups, choices, (start, 0))
