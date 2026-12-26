"""Independent score checks, a sampled run and the automatic sampler."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from itertools import product
from json import dumps
from math import comb
from random import Random

from faces import Product, collect, discover, learn, table_score
from shadow import subsets
from trees import bits, demand, predict, summary
from verify import functions, minimum


def direct(table, free, fixed_ones, mask):
    """Minimum number of completions testing mask under any query order."""
    if mask & ~free:
        return 0

    @cache
    def rec(rem, ones):
        if not rem & mask:
            return 1 << rem.bit_count()
        if table[ones] == table[ones | rem]:
            return 0
        return min(rec(rem ^ i, ones)+rec(rem ^ i, ones | i) for i in bits(rem))
    return Fraction(rec(free, fixed_ones), 1 << free.bit_count())


def reference(table, biases):
    """Sum the minima over all faces, with no integration shortcut."""
    n = len(biases)
    full = (1 << n)-1
    q = [Fraction(0) for _ in table]
    weights = [(max(0, 1-2*p), 2*min(p, 1-p), max(0, 2*p-1)) for p in biases]
    for code in product(range(3), repeat=n):
        free = ones = 0
        chance = Fraction(1)
        for j, c in enumerate(code):
            chance *= weights[j][c]
            if c == 1:
                free |= 1 << j
            elif c == 2:
                ones |= 1 << j
        if chance:
            for m in subsets(free):
                q[m] += chance*direct(table, free, ones, m)
    demand(q[0] == 1 and len(q) == full+1, 'bad normalization')
    return q


def exact(table, numerator):
    n = len(numerator)
    model = Product(Fraction(a, 4) for a in numerator)
    rows, total, is_exact = model.centers(None, 1 << n)
    demand(is_exact, 'shortcut not reached')
    scores = [model.factor(m)*table_score(m, table.__getitem__, rows, total)
              for m in range(len(table))]
    demand(scores == reference(table, model.biases), 'face integration mismatch')
    size, _ = minimum(table)
    demand(sum(scores) <= size, 'sum inequality')
    for m, q in enumerate(scores):
        demand(all(scores[m ^ i] >= q for i in bits(m)), 'heredity')
        demand(q*(1 << m.bit_count()) <= size, 'width')
    return sum(scores)


def small():
    configurations = masks = 0
    for n in range(5):
        for j, v in enumerate(functions(n)):
            t = tuple(v >> z & 1 for z in range(1 << n))
            for numerator in [[2]*n, [(1+3*i+j) % 5 for i in range(n)], [(3*i+j) % 5 for i in range(n)]]:
                exact(t, numerator)
                configurations += 1
                masks += len(t)
    f = tuple(int(x & 3 == 3 or x & 12 == 12 or x & 48 == 48) for x in range(64))
    values = [str(exact(f, ns)) for ns in [[2]*6, [1, 3, 3, 2, 3, 1], [0, 4, 2, 1, 3, 2]]]
    print(dumps(dict(case='exact', configurations=configurations, masks=masks,
                     six_bit_sums=values), sort_keys=True), flush=True)


def random_samples():
    # Never visit the whole cube in either of these two runs.
    n = 18
    coordinates = [1, 6, 13]
    U = sum(1 << i for i in coordinates)
    model = Product(Fraction(3, 4) if i in coordinates else Fraction(1, 2) for i in range(n))
    for j, sampler in enumerate([model, model.draw]):
        @cache
        def ask(x):
            demand(0 <= x < 1 << n, 'cube')
            return int(x & U == U)
        stats = {}
        masks = collect(n, 4, Fraction(1, 8), ask, sampler, rng=Random(407+j), stats=stats)
        # A single preferred bit has score (1/2)(3/4)^2, a pair
        # (1/2)^2(3/4)/2, and a triple (1/2)^3/4.
        demand(masks is not None and not stats['exact'] and stats['batch'] < 1 << n, 'sampling')
        demand(all(1 << i in masks for i in coordinates), 'missing required set')
        demand(all(m & ~U == 0 and m != U for m in masks), 'forbidden set')
        print(dumps(dict(case=('product', 'faces')[j], n=n, seed=407+j,
                         queries=ask.cache_info().misses, **stats), sort_keys=True), flush=True)


def example():
    # Two anonymous width-three terms. The forecast is computed from the
    # oracle, and the final error is checked on all inputs.
    n = 6
    terms = 0b100101, 0b011010
    def ask(x):
        return int(any(x & u == u for u in terms))
    t = tuple(map(ask, range(1 << n)))
    s, _ = minimum(t)
    for seed, sampler in [(506, None), (507, Product([Fraction(3, 4)]*n).draw)]:
        report = {}
        tree = learn(n, s, Fraction(1, 32), ask, sampler=sampler,
                     tau=Fraction(1, 32), seed=seed, stats=report)
        demand(tree is not None and summary(tree) == (s, n), 'ordinary tree size')
        demand(all(predict(tree, x) == y for x, y in enumerate(t)), 'truth table')
        if sampler is None:
            demand(report['preferred'] == (1 << n)-1 and report['scale'] == 4, 'discovery')
        print(dumps(dict(case='learn', n=n, seed=seed, **report), sort_keys=True), flush=True)


def guarded():
    # A real draw of the preliminary sampler on a larger hidden partition.
    # Only discovery runs here. No full tree is built in this experiment.
    w, m, H = 6, 44, 124
    n = m*w+H
    idx = list(range(n))
    Random(319).shuffle(idx)
    A = sum(1 << i for i in idx[:H])
    blocks = [sum(1 << i for i in idx[j:j+w]) for j in range(H, n, w)]
    calls = 0
    def ask(x):
        nonlocal calls
        calls += 1
        demand(0 <= x < 1 << n, 'cube')
        return int(4*(x & A).bit_count() >= 3*H or any(x & u == u for u in blocks))
    stats = {}
    model = discover(n, ask, Random(821), stats)
    demand(stats['preferred'] == (1 << n)-1-A and stats['scale'] == 8, 'wrong tilt')
    demand(all(p == (Fraction(1, 2) if A >> j & 1 else Fraction(7, 8))
               for j, p in enumerate(model.biases)), 'wrong product')
    print(dumps(dict(case='guarded', n=n, data=m*w, guard=H, memberships=calls,
                     seed=821, permutation=319, samples=stats['samples'], scale=stats['scale']),
                sort_keys=True), flush=True)


def checks():
    # For fixed K one-positions and h zero-positions, test the random
    # placement bound against every possible weight of the blind center.
    tests = 0
    for n in range(2, 41):
        for K in range(1, n):
            for h in range(1, n-K+1):
                for w in range(n+1):
                    a = comb(n-K-h, w-K) if w >= K else 0
                    demand(a*comb(K+h, h) <= comb(n, w), 'permutation bound')
                    tests += 1
    print(dumps(dict(case='placement', tests=tests), sort_keys=True))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--guard', action='store_true')
    if parser.parse_args().guard:
        guarded()
    else:
        small()
        random_samples()
        example()
        checks()
