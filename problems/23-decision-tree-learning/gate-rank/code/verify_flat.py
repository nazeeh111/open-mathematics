"""Check strong learners, permutation averages and the tensor-free depth cap."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from json import dumps
from math import comb
from random import Random

from flat import ensemble, fit, learn, learn_monotone
from trees import demand, leaves, predict, summary
from verify import functions, minimum
from verify_ranks import split


def emit(**row):
    print(dumps(row, sort_keys=True), flush=True)


@cache
def optimal(t, d):
    if d == 0 or len(set(t)) == 1:
        return 1
    return min(sum(optimal(v, d-1) for v in split(t, i)) for i in range(len(t).bit_length()-1))


def exact_tests():
    examples = inputs = truncated = 0
    for n in range(5):
        for v in functions(n):
            t = tuple(v >> x & 1 for x in range(1 << n))
            s, _ = minimum(t)
            stats = {}
            y = learn_monotone(n, s, Fraction(3, 4), lambda x: t[x], stats=stats)
            d = stats.get('cap', n)
            l, r = summary(y)
            demand(l == optimal(t, d) and l <= s and r <= d, 'capped size')
            for mask, bits, label in leaves(y):
                if mask.bit_count() < d:
                    demand(all(b == label for x, b in enumerate(t) if x & mask == bits), 'before cap')
            bad = sum(predict(y, x) != b for x, b in enumerate(t))
            demand(4*bad <= 3*len(t), 'error')
            truncated += int(l < s)
            examples += 1
            inputs += len(t)
    emit(case='monotone', n=4, examples=examples, inputs=inputs, smaller=truncated)


def boolean_tests():
    seen = points = 0
    for n in range(4):
        for truth in range(1 << (1 << n)):
            t = tuple(truth >> x & 1 for x in range(1 << n))
            s, _ = minimum(t)
            a = learn(n, s, Fraction(1, 5), lambda x: t[x])
            demand(summary(a)[0] == s and all(predict(a, x) == b for x, b in enumerate(t)),
                   'Boolean fit')
            seen += 1
            points += len(t)
    emit(case='arbitrary', n=3, examples=seen, inputs=points)


def small_bias(n, m):
    rows = Counter(ensemble(n, m))
    demand(sum(rows.values()) == 1 << (2*m), 'batch length')
    coeff = [rows[x] for x in range(1 << n)]
    for i in range(n):
        j = 1 << i
        for x in range(1 << n):
            if not x & j:
                coeff[x], coeff[x | j] = coeff[x]+coeff[x | j], coeff[x]-coeff[x | j]
    largest = max(abs(v) for v in coeff[1:])
    demand(largest <= (n-1)*(1 << m), 'Walsh bound')
    emit(case='bias', n=n, m=m, words=coeff[0], supports=len(rows), max_bias=str(Fraction(largest, coeff[0])))


def risk():
    # Optimize the exact orbit average on samples, comparing with an
    # ungrouped DP on the explicitly permuted multiset, with repetitions.
    rng = Random(6200)
    groups = (3, 28)
    perms = [a+b for a, b in product(permutations(range(2)), permutations(range(2, 5)))]
    trials = 0
    for _ in range(6):
        counts = Counter()
        rows = []
        for _ in range(8):
            x, y = rng.randrange(32), rng.randrange(2)
            counts[tuple((x & g).bit_count() for g in groups), y] += 1
            rows.extend((sum(((x >> j) & 1) << k for k, j in enumerate(q)), y) for q in perms)

        @cache
        def slow(mask, val, d, budget):
            costs = [sum(1 for x, y in rows if x & mask == val and y != b) for b in (0, 1)]
            if d and budget > 1:
                for j in range(5):
                    i = 1 << j
                    if not mask & i:
                        for k in range(1, budget):
                            costs.append(slow(mask | i, val, d-1, k)
                                         + slow(mask | i, val | i, d-1, budget-k))
            return min(costs)

        for d, s in [(1, 2), (2, 3), (4, 6)]:
            stats = {}
            tree = fit(groups, counts, d, s, stats)
            actual = sum(predict(tree, x) != y for x, y in rows)
            demand(actual == slow(0, 0, d, s) and Fraction(stats['loss']) == Fraction(actual, len(rows)),
                   'permutation average')
            trials += 1
    emit(case='risk', trials=trials, group_order=len(perms))


def almost():
    n = 14
    target = lambda x: int(x.bit_count() >= 2 or x == 1)
    # Test bit zero first. On 1 stop, otherwise count two among n-1.
    size = 1 + (n-1) + comb(n-1, 2)
    stats = {}
    t = learn(n, size, Fraction(1, 4), target, stats=stats)
    l, d = summary(t)
    error = Fraction(sum(predict(t, x) != target(x) for x in range(1 << n)), 1 << n)
    demand(stats['groups'] == 1 and Fraction(stats['spent']) > 0, 'missing approximate swap')
    demand(error <= Fraction(1, 4) and l <= size and d < n, 'size-preserving learner')
    emit(case='almost', n=n, size=size, error=str(error), stats=stats, leaves=l, depth=d)
    # The first bit is frequent, while one of the other thirteen bits is
    # dummy and differs only on a very rare edge from each conjunct.
    rare = (1 << (n-1))-2
    f = lambda x: int(bool(x & 1) or x & rare == rare)
    stats = {}
    t = learn(n, n, Fraction(1, 4), f, stats=stats)
    l, d = summary(t)
    errors = sum(predict(t, x) != f(x) for x in range(1 << n))
    demand(stats['groups'] == 2 and Fraction(stats['spent']) > 0, 'two approximate classes')
    demand(l == 2 and d == 1 and errors == 2, 'rare perturbation')
    emit(case='almost_literal', n=n, size=n, error=str(Fraction(errors, 1 << n)),
         stats=stats, leaves=l, depth=d)


if __name__ == '__main__':
    small_bias(8, 4)
    small_bias(12, 6)
    risk()
    boolean_tests()
    exact_tests()
    almost()
