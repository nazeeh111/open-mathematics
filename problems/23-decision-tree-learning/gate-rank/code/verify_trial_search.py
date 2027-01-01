"""Exact finite checks for approximate fitting and the proposal bound."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from random import Random

from trees import bits, demand, predict
from trial_search import fit
from verify_pair_votes import emit
from verify_ranked import inspect


def budget_test():
    count = [1]
    for b in range(1,61):
        t = 1+sum((3 << c)*(j+1)*count[b-c] for c in range(1,b+1)
                  for j in range(1,c+1))
        demand(t <= 32**b,'sampling budget exceeded')
        count.append(t)
        if b in (1,2,3,10,20,30,40,50,60):
            emit(budget=b, calls=t, bound=32**b)


def benchmark(n,f,budget):
    """Best uniform error using ANY tree of depth <= budget. Units
    are full-cube strings. This oracle is independent of both learners.
    """
    @cache
    def score(xs, left):
        p = sum(f(x) for x in xs)
        best = min(p,len(xs)-p)
        if left and best:
            for i in range(n):
                lo = tuple(x for x in xs if not x >> i & 1)
                hi = tuple(x for x in xs if x >> i & 1)
                if lo and hi:
                    best = min(best,score(lo,left-1)+score(hi,left-1))
        return best
    return score(tuple(range(1 << n)),budget)


def sweep():
    # With monotone=False no terminal shortcut is used. At b=n all
    # questions fit, for every Boolean truth table, monotone or otherwise.
    totals = Counter()
    for n in range(4):
        for word in range(1 << (1 << n)):
            f = lambda x: word >> x & 1
            for b in range(n+1):
                tree, estimate = fit(n,b,Fraction(1,4),f,monotone=False)
                size,depth = inspect(tree,n)
                error = sum(f(x) != predict(tree,x) for x in range(1 << n))
                demand(estimate*(1 << n) == error,'measured risk')
                optimum = benchmark(n,f,b)
                demand(optimum <= error and depth <= b and size <= 1 << b,'invalid tree')
                demand(b < n or not error,'missing full batch')
                totals.update(cases=1, words=1 << n, leaves=size, exact=(error==0),
                              optimal=(error==optimum))
    emit(mode='all_labels', **totals)


def proposal(free,ones,j,c,query,random):
    """A dyadic sampler that sometimes abstains; the implementation is
    bounded time even when the number of coordinates is not a power of two.
    """
    group = tuple(bits(free))
    if j != 1:
        return None
    index = random.getrandbits((len(group)-1).bit_length())
    return group[index:index+1] if index < len(group) else None


def one_case():
    # Seeded trials are diagnostics. The probability theorem assumes
    # independent uniform bits at each draw.
    n = 13
    def f(x):
        return int(x & 1 and (x >> 1).bit_count() >= 6)
    opt = benchmark(n,f,1)
    words = 1 << n
    demand(opt == sum(f(x) != (x & 1) for x in range(words)), 'best one question')
    for rngid in (0,1,7,24):
        for bank in (False,True):
            b = 2
            stats = {}
            tree,est = fit(n,b,Fraction(1,4),f,propose=proposal if bank else None,
                           rng=Random(rngid),stats=stats)
            size,depth = inspect(tree,n)
            errors = sum(f(x) != predict(tree,x) for x in range(words))
            demand(size <= (n+1) << b and stats['calls'] <= (32 if bank else 8)**b,
                   'work or leaf bound')
            demand(stats['sample_means'] and 0 < errors < words//2,'sampling exercise')
            emit(proposals=bank,seed=rngid,n=n,words=words,one_question_errors=opt,
                 estimate=str(est),errors=errors,leaves=size,depth=depth,info=stats)


def dense():
    # A complete binary branch choice has probability 1 under any singleton
    # distribution. All singleton choices on a threshold are equally good.
    n,b = 8,2
    def high(x):
        return int(x.bit_count() >= 4)

    def any_bit(free,ones,j,c,query,random):
        if j > 1:
            return None
        order = list(bits(free))
        return (order[random.getrandbits(5) % len(order)],)

    opt = benchmark(n,high,b)
    for seed in range(4):
        stats = {}
        tree,est = fit(n,b,Fraction(1,16),high,propose=any_bit,
                       rng=Random(seed),monotone=False,stats=stats)
        size,depth = inspect(tree,n)
        errors = sum(high(x) != predict(tree,x) for x in range(1 << n))
        demand(errors == opt == est*(1 << n),'quantile mismatch')
        demand(stats['calls'] <= 32**b and depth <= b,'size')
        emit(seed=seed,mode='threshold',leaves=size,words=1 << n,errors=errors,
             optimum=opt,info=stats)

    # If a rare restriction is discarded its complete uniform mass is paid.
    def rare(x):
        return int((x & 7) == 7 or (x >> 3) == 31)
    table = []
    for b in range(4):
        tree,est = fit(n,b,Fraction(1,16),rare)
        size,depth = inspect(tree,n)
        errors = sum(rare(x) != predict(tree,x) for x in range(1 << n))
        demand(errors == est*(1 << n),'dropped a small branch')
        table.append([b,errors,size,depth])
    demand(table[0][1] == 39 and table[-1][1] == 0 and
           all(x[1]>=y[1] for x,y in zip(table,table[1:])), 'risk curve')
    emit(mode='rare',n=n,words=1 << n,risk=table)


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('mode',choices=('cost','small','rare','sample'))
    args = cli.parse_args()
    dict(cost=budget_test,small=sweep,rare=dense,sample=one_case)[args.mode]()
