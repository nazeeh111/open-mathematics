"""Independent finite checks of the two-partition and prefix calculations.

The graph here has b=2, so it only illustrates the rule and exact width.
The large-graph existence and asymptotic lower bound are proved on paper.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

import orientations as ot
from shadow import subsets
from trees import bits, demand
from verify_orientations import emit, exercise, exhaustive


def stars():
    # The two perfect matchings are the identity and a 4-cycle.
    b, m = 2, 4
    n = b*m+2
    edges = [(i, (i+j) % m) for i in range(m) for j in range(b)]
    left, right = [[sum(4 << a for a, edge in enumerate(edges) if edge[j] == i)
                    for i in range(m)] for j in (0, 1)]
    demand(all((x & y).bit_count() <= 1 for x in left for y in right), 'simple graph')
    full = (1 << n)-1

    def label(x):
        z = bool(x & 2)
        if x & 1:
            return int(z or any(s & x == s for s in left))
        return int(z and all(s & x for s in right))

    table = [label(x) for x in range(full+1)]
    demand(all(table[x] <= table[x | i] for x in range(full+1) for i in bits(full ^ x)),
           'monotone')
    # A given order must distinguish all residual vectors after each cut.
    # Minimize maximum width by choosing the last element of each prefix set.
    peak = {0: 1}
    for prefix in range(1, full+1):
        suffix = tuple(subsets(full ^ prefix))
        count = len({bytes(table[x | y] for y in suffix) for x in subsets(prefix)})
        peak[prefix] = max(count, min(peak[prefix ^ i] for i in bits(prefix)))
    best, common = exhaustive(n, label)
    demand(best == 1 and common >= m*(b-1), 'common versus separate')
    # Ask c and z, then scan at most m disjoint groups on each live side.
    size = 2*(1+sum(b**i for i in range(m+1)))
    for method in (ot.learn_flat, ot.learn, ot.learn_local):
        log, wrong, _ = exercise(method, n, size, F(1, 2 << n), label, shortcut=False)
        demand(not wrong, 'not exact')
        emit(test='two partitions', bits=n, states=peak[full], pure=best,
             joint=common, learner=method.__name__, leaves=log['leaves'],
             positive=sum(table), queries=log['queries'])


def partitions(n, blocks=()):
    """All unlabeled partitions of {0,...,n-1}, each once."""
    if not n:
        yield blocks
        return
    item = n-1
    for i, block in enumerate(blocks):
        yield from partitions(item, blocks[:i]+(block+(item,),)+blocks[i+1:])
    yield from partitions(item, blocks+((item,),))


def law(lengths):
    # Multiplicity of each vector of indicators for all-one substrings.
    return [prod(1 if word >> j & 1 else (1 << a)-1 for j, a in enumerate(lengths))
            for word in range(1 << len(lengths))]


def prefixes(b, early):
    """Check every state partition of three prefix success indicators."""
    u = len(early)
    m = 1 << b
    late = tuple(b-a for a in early)
    p, q = law(early), law(late)
    mass = sum(p)*sum(q)
    nu = F(u, m)
    qmax = F(1, 1 << min(late))
    pmax = F(1, 1 << min(early))
    demand(mass == m**u, 'total mass')
    actual = F(sum(p[x]*q[y] for x in range(8) for y in range(8) if x & y), mass)
    demand(actual == 1-F(m-1, m)**u and actual >= nu-nu*nu/2, 'marginal')
    # Given a state, the optimal prediction for each suffix is majority.
    # For two independent conditional prefixes the joint-win numerator is
    # the square of the winning prefix mass, normalized by the state mass.
    stats = {}
    for mask in range(1, 256):
        group = tuple(j for j in range(8) if mask >> j & 1)
        size = sum(p[j] for j in group)
        count = joint = diagonal = diff = 0
        for y, weight in enumerate(q):
            win = sum(p[x] for x in group if x & y)
            count += weight*min(win, size-win)
            joint += weight*win*win
            diagonal += weight*sum(sum(p[x] for x in group if x & y & i)**2
                                   for i in (1, 2, 4))
            diff += weight*sum(p[x]*p[z] for x in group for z in group
                               for i, j in product((1, 2, 4), repeat=2)
                               if i != j and x & i & y and z & j & y)
        stats[mask] = F(count, mass), F(joint, size*mass), F(diagonal, size*mass), F(diff, size*mass)
    best = {}
    counts = Counter()
    for partition in partitions(8):
        w = len(partition)
        rows = [stats[sum(1 << j for j in group)] for group in partition]
        error, together, same, distinct = (sum(col) for col in zip(*rows))
        # floor(log_2 w) also works here. For w >= 2 the sum of the
        # three conditional variances is bounded by 3/4 < 1.
        demand(error >= actual-together and together <= same+distinct, 'coupling')
        demand(same <= nu*pmax+qmax*(w.bit_length()-1), 'repeated witness')
        demand(distinct <= nu**2+nu*qmax, 'different witnesses')
        counts[w] += 1
        best[w] = min(best.get(w, F(1)), error)
    demand(sum(counts.values()) == 4140 and best[8] == 0, 'enumeration')
    emit(test='prefixes', b=b, early=early, partitions=sum(counts.values()),
         marginal=str(actual), best=[str(best[j]) for j in range(1, 9)])


if __name__ == '__main__':
    stars()
    prefixes(2, (1, 1, 1))
    prefixes(3, (1, 2, 1))
