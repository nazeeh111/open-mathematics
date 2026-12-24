"""Uniform-example learner for increasing read-once AND/OR targets.

Weighted records are (input mask, 0/1 label, positive integer multiplicity).
fit is deterministic given the records. For a worst-case guarantee use at
least sample_bound independent uniform examples. A full uniform table also
gives exact moments without randomness.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt

from trees import bits, cap, ceil_log, demand, induce, schedule, unfold


def thresholds(n, size, epsilon):
    eps = Fraction(epsilon)
    depth = cap(n, size, eps / 4)
    tau = eps / (16 * max(1, n))
    rho = tau / ((1 << (depth + 4)) * max(1, n))
    return depth, tau, rho


def sample_bound(n, size, epsilon, failure=Fraction(1, 3)):
    """Sufficient, generally very conservative. Bounds raw signed moment errors."""
    demand(0 < failure < 1, "bad failure probability")
    _, _, rho = thresholds(n, size, epsilon)
    tol = rho ** 2 / 64
    power = 2 * n + 2 * ceil_log(n + 2) + ceil_log(1 / Fraction(failure)) + 2
    q = (32 * power) / (tol ** 2)
    return (q.numerator + q.denominator - 1) // q.denominator


def moments(rows, i):
    return sum(w * y * (1 if x & i else -1) for x, y, w in rows)


def fit(n, size, epsilon, records, trace=None):
    """Fit and unfold. On inconsistent pair signs use a constant fallback."""
    depth, tau, rho = thresholds(n, size, epsilon)
    rows = list(records)
    demand(rows and all(0 <= x < 1 << n and y in (0, 1) and w > 0 for x, y, w in rows),
           "empty or invalid records")
    total = sum(w for _, _, w in rows)
    # Ignore differences below the sampling fluctuation. At the sufficient
    # sample size these floors are inactive, including in rare subcubes.
    uniform_table = (len(rows) == 1 << n and len({x for x, _, _ in rows}) == len(rows)
                     and all(w == rows[0][2] for _, _, w in rows))
    noise = 0 if uniform_table else (n + 1).bit_length() * 8
    cutoff = max(total * rho, isqrt(total * noise))
    active = sum(i for i in bits((1 << n) - 1) if 2 * moments(rows, i) >= cutoff)
    graph = {i: 0 for i in bits(active)}
    for i, j in combinations(bits(active), 2):
        mixed = sum(y * w * (1 if bool(x & i) == bool(x & j) else -1) for x, y, w in rows)
        if mixed > 0:
            graph[i] |= j
            graph[j] |= i
    root = induce(active, graph) if active else None
    order = schedule(root)[0] if root is not None else ()
    if trace is not None:
        trace(active, graph, order)

    def step(state):
        local, pos, d = state
        while d < depth and pos < len(order):
            i = order[pos]
            pos += 1
            # The subcube mass is known. Divide by the original total.
            if (2 << d) * moments(local, i) >= max(total * tau, isqrt((total * noise) << d)):
                lo, hi = [], []
                for row in local:
                    (hi if row[0] & i else lo).append(row)
                return i, (lo, pos, d + 1), (hi, pos, d + 1)
        return int(sum((2 * y - 1) * w for _, y, w in local) >= 0)

    return unfold((rows, 0, 0), step)


def learn(n, size, epsilon, examples):
    """Use a finite iterable of (input mask, label) examples."""
    counts = Counter(examples)
    return fit(n, size, epsilon, ((x, y, w) for (x, y), w in counts.items()))
