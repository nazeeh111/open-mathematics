"""Check actual lift witnesses, exceptions and the ordinary output."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from json import dumps
from math import comb

from lifted import learn, union_of_primes
from trees import bits, demand, predict, summary
from verify import functions, minimum
from verify_gates import direct_primes


def certificate_tree(t, n, legal):
    """Minimize count of illegal leaves independently of the learner.

    For equal exception counts minimize leaves. A prefix need not be
    extended after its label becomes constant in the tested models unless
    more pins improve the objective, so include both possibilities.
    """
    full = (1 << n)-1

    @cache
    def best(free, ones):
        offers = []
        if t[ones] == t[ones | free]:
            b = t[ones]
            support = ones if b else full ^ free ^ ones
            offers.append((int(support not in legal[b]), 1))
            if offers[0][0] == 0:
                return offers[0]
        for i in bits(free):
            a, l = best(free ^ i, ones)
            c, r = best(free ^ i, ones | i)
            offers.append((a+c, l+r))
        return min(offers)
    return best(full, 0)


def tested(t, n, size, q, a, out, required=True):
    def ask(x):
        demand(0 <= x < 1 << n, 'query domain')
        return t[x]
    stats = {}
    tree = learn(n, size, Fraction(1, 8), ask, order=q, exceptions=a, stats=stats)
    out['attempts'] += 1
    if tree is None:
        demand(not required, 'missed comparator')
        out['rejected'] += 1
        return
    count, d = summary(tree)
    demand(all(predict(tree, x) == b for x, b in enumerate(t)), 'full-depth semantics')
    demand(count == stats['expanded'] and d <= n, 'expansion')
    demand(stats['upper'] <= size and (a or count <= size), 'size accounting')
    out['successes'] += 1
    out['terms'] += stats['fallbacks']
    out['checked'] += len(t)
    out['max_states'] = max(out['max_states'], stats['states'])
    out['max_output'] = max(out['max_output'], count)


def case(n, v, out):
    t = tuple(v >> x & 1 for x in range(1 << n))
    prime = [direct_primes(t, b) for b in (0, 1)]
    h = sum(map(len, prime))
    size = minimum(t)[0]
    demand(size >= h, 'prime count')
    tested(t, n, size, 1, size-h, out)
    out['tight'] += size == h
    out['excess'] += size-h
    if n <= 4:
        pair = [{u | v for u, v in product(fam, repeat=2)} for fam in prime]
        for b in (0, 1):
            for u in range(1 << n):
                possible = union_of_primes((1 << n)-1, lambda x: t[x], b, u, 2)
                demand(possible == (u in pair[b]), 'union membership')
        bad, leaves = certificate_tree(t, n, pair)
        tested(t, n, max(size, leaves), 2, bad, out)
        out['unions'] += bad == 0


def hand():
    # A later hit after an early failure matters, even with no exceptions.
    v = 4243122176
    t = tuple(v >> x & 1 for x in range(32))
    r = {}
    tree = learn(5, 15, Fraction(1, 8), t.__getitem__, stats=r)
    demand(tree is not None and all(predict(tree, x) == b for x, b in enumerate(t)),
           'missed a later successful lift')
    demand(summary(tree)[0] <= 15, 'late-hit budget')
    print(dumps(dict(case='later', table=str(v), tree=summary(tree), stats=r),
                sort_keys=True), flush=True)
    r = {}
    demand(learn(64, 1, Fraction(1, 1 << 20), lambda x: 1, stats=r) == 1 and
           r['batch'] == 1 << 64, 'batch length overflow')
    print(dumps(dict(case='constant', stats=r), sort_keys=True), flush=True)
    for v in [18373784884163379200, 18225197432675762176]:
        out = Counter()
        t = tuple(v >> x & 1 for x in range(64))
        s = minimum(t)[0]
        h = sum(len(direct_primes(t, b)) for b in (0, 1))
        for q, a in ((1, 0), (1, 1), (1, 2), (2, 0)):
            tested(t, 6, s, q, a, out, a >= s-h)
        print(dumps(dict(case='six', table=str(v), **out), sort_keys=True), flush=True)
    # A tight threshold on 12 bits, cut strictly before the full dimension.
    n = 12
    s = comb(n, 2)+n
    t = tuple(int(x.bit_count() >= 2) for x in range(1 << n))
    stats = {}
    tree = learn(n, s, Fraction(3, 4), lambda x: t[x], stats=stats)
    count, d = summary(tree)
    wrong = sum(predict(tree, x) != y for x, y in enumerate(t))
    demand(d < n and count <= s and 4*wrong <= 3*len(t), 'threshold')
    print(dumps(dict(case='threshold', n=n, depth=d, leaves=count, size=s, errors=wrong,
                     stats=stats), sort_keys=True), flush=True)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--dimension', type=int, choices=range(6))
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    p.add_argument('--extra', action='store_true')
    args = p.parse_args()
    if args.extra:
        hand()
    else:
        for n in (range(6) if args.dimension is None else [args.dimension]):
            out = Counter(n=n)
            for ix, v in enumerate(functions(n)):
                if ix < args.start:
                    continue
                if args.stop is not None and ix >= args.stop:
                    break
                try:
                    case(n, v, out)
                except Exception as e:
                    raise ValueError((n, ix, v)) from e
            print(dumps(out, sort_keys=True), flush=True)
