"""A fixed query list. Its contents depend only on n, rank and epsilon."""
from collections import Counter
from fractions import Fraction
from statistics import median_low

from by_rank import Limits, from_table
from sampling import biased_masks, check, log_up


def maps(n, q):
    """Place one name at a time in a bucket of least collision weight.

    At a new row, pairs have weights 2^(number of previous collisions).
    This is conditional expectation with a common factor on unfixed pairs.
    """
    if n <= q:
        yield tuple(range(n))
        return
    old = Counter()
    for _ in range(q*log_up(4*n)):
        h = []
        for i in range(n):
            scores = [0]*q
            for j, b in enumerate(h):
                scores[b] += 1 << old[i, j]
            best = min(range(q), key=scores.__getitem__)
            for j, b in enumerate(h):
                if b == best:
                    old[i, j] += 1
            h.append(best)
        yield tuple(h)


def lift(y, h):
    return sum(((y >> b) & 1) << i for i, b in enumerate(h))


def batch(n, q, degree, *, direct=False):
    """Each row contains a map, a multiset of words, and required evaluations."""
    if direct:
        cube = range(1 << n)
        yield tuple(range(n)), cube, cube
        return

    def requested():
        for word in biased_masks(q, degree):
            yield word
            for j in range(q):
                yield word ^ (1 << j)

    for h in maps(n, q):
        yield h, biased_masks(q, degree), requested()


def observe(plan, ask):
    """All calls to the oracle occur in this pass, before variable selection."""
    seen, tables = {}, []
    for h, base, keys in plan:
        labels = {}
        for y in keys:
            x = lift(y, h)
            if x not in seen:
                seen[x] = bool(ask(x))
            labels[y] = seen[x]
        freq = Counter(base)
        tables.append((h, freq, labels))
    return tables, len(seen)


def statistics(tables):
    def influence(i):
        j = i.bit_length()-1
        scores = []
        for h, freq, labels in tables:
            change = 1 << h[j]
            hits = sum(m for y, m in freq.items() if labels[y] != labels[y ^ change])
            scores.append(Fraction(hits, sum(freq.values())))
        return median_low(scores)

    def joint(fixed, ones, b):
        scores = []
        for h, freq, labels in tables:
            hits = sum(m for y, m in freq.items()
                       if labels[y] == b and lift(y, h) & fixed == ones)
            scores.append(Fraction(hits, sum(freq.values())))
        return median_low(scores)

    return influence, joint


def learn(n, rank, epsilon, oracle):
    """No monotonicity assumption. A violated rank promise can cause failure."""
    limits = Limits(n, min(rank, n), Fraction(epsilon))
    m = limits.width
    q = 16*(2*m+limits.depth+2)**2
    beta = limits.tau/(16*m*m)
    degree = log_up(q/beta)
    direct = (1 << n) <= (q+1)*(1 << (2*degree))*q*log_up(4*n)
    tables, count = observe(batch(n, q, degree, direct=direct), oracle)
    tree, log = from_table(limits, *statistics(tables))
    check(tree is not None, 'no tree within the promised rank')
    return tree, dict(queries=count, direct=direct, **log)
