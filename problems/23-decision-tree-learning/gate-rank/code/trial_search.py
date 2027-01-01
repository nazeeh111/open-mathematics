"""Approximation by searching for groups of questions.

Two choices of search are provided. By default, try intervals and
subsets in the estimated order of conditional influence. Alternatively
supply a sampler for batches. See the paper for the respective benchmarks.
All oracle inputs and bit names are integer masks, as in frequency.py.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from random import SystemRandom

from frequency import assemble, offers, ranking, simple
from trees import bits, demand


def fit(n, budget, tolerance, ask, *, margin=1, propose=None, monotone=True,
        rng=None, stats=None):
    """Return an ordinary tree and its estimated error as a Fraction.

    With a sampler, propose(free, ones, j, cost, query, rng) returns j
    distinct free singleton masks, or None (no proposal). This sampler
    must use fresh randomness and be independent of the earlier search.
    With no sampler, margin controls precision of influence estimates.
    Set monotone=False to disable every monotonicity-based shortcut.
    Pass a Fraction for exact numerical parameters.
    """
    tol, gap = Fraction(tolerance), Fraction(margin)
    demand(n >= 0 and budget >= 0 and 0 < tol < 1 and 0 < gap <= 1, 'parameters')
    random = SystemRandom() if rng is None else rng
    count = Counter()
    # ln(12 max(1,n) 32^budget) <= bitlength(12 max(1,n)) + 5*budget.
    log_bound = (12*max(1,n)).bit_length() + 5*budget
    m = 2*log_bound*tol.denominator**2
    labels = (m+tol.numerator**2-1)//tol.numerator**2
    m = 9*log_bound*gap.denominator**2
    scores = (m+2*gap.numerator**2-1)//(2*gap.numerator**2)

    @cache
    def query(x):
        demand(0 <= x < 1 << n, 'query outside cube')
        y = ask(x)
        demand(y in (0,1), 'non-Boolean answer')
        return int(y)

    def mean(free, value):
        size = 1 << free.bit_count()
        if size <= labels:
            count['exact_means'] += 1
            total, x = 0, free
            while True:
                total += value(x)
                if not x:
                    return Fraction(total,size)
                x = (x-1) & free
        count['sample_means'] += 1
        total = sum(value(random.getrandbits(free.bit_length()) & free)
                    for _ in range(labels))
        return Fraction(total,labels)

    def choices(free, ones, value, room):
        if propose is None:
            order = ranking(free, value, scores, random, count)
            for c,s in offers(order,room):
                yield c,s,1
            return
        for c in range(1,room+1):
            for j in range(1,min(c,free.bit_count())+1):
                for _ in range(3 << (c-j)):
                    count['proposals'] += 1
                    batch = propose(free,ones,j,c,query,random)
                    if batch is None:
                        continue
                    batch = tuple(batch)
                    demand(len(batch) == len(set(batch)) == j and
                           all(i > 0 and i.bit_count() == 1 and i & free for i in batch),
                           'malformed proposal')
                    yield c,batch,j+1

    def search(free, ones, room):
        count['calls'] += 1

        def value(x):
            return query(x | ones)

        if monotone:
            ans = simple(free,value)
            if ans is not None:
                count['certified'] += 1
                return ans,Fraction(0)
        y = mean(free,value)
        tree,cost = int(2*y > 1),min(y,1-y)
        if not room or not free:
            return tree,cost
        for charge,chosen,reps in choices(free,ones,value,room):
            count['batches'] += 1
            active = free ^ sum(chosen)
            children = []
            total = Fraction(0)
            for w in range(1 << len(chosen)):
                add = sum(i for p,i in enumerate(chosen) if w >> p & 1)
                best = None
                for _ in range(reps):
                    cand = yield active,ones | add,room-charge
                    if best is None or cand[1] < best[1]:
                        best = cand
                children.append(best[0])
                total += best[1]
            loss = total / len(children)
            if loss < cost:
                tree,cost = assemble(chosen,children),loss
        return tree,cost

    frames = [search((1 << n)-1, 0, budget)]
    answer = None
    while frames:
        try:
            spec = frames[-1].send(answer)
            frames.append(search(*spec))
            answer = None
        except StopIteration as done:
            frames.pop()
            answer = done.value
    count['queries'] = query.cache_info().misses
    count['mean_sample_bound'] = labels
    count['influence_sample_bound'] = scores
    if stats is not None:
        stats.update(count)
    return answer
