"""Exhaustive gate checks with resumable dimension and index ranges."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
import json
from random import Random

from compiler import Plan, combine
import learner
from modules import Op, evaluate, identify, postorder, primes
from trees import bits, demand, leaves, predict, summary
from verify import functions, minimum


def rank(t):
    return 0 if isinstance(t, int) else combine(rank(t.low), rank(t.high))


def direct_primes(v, value):
    full = len(v)-1
    return {x if value else full ^ x for x,y in enumerate(v)
            if y == value and all(v[x ^ i] != value for i in bits(x if value else full ^ x))}


def check(n, truth, out, forced_cap=None, counts=False, classes=False):
    size, r = minimum(truth)
    calls = 0

    def ask(x):
        nonlocal calls
        calls += 1
        return truth[x]

    stats = Counter()
    if classes:
        root = learner.identify(n, size, ask, stats=stats)
    else:
        root = identify(n, size, ask, stats=stats, counts=counts)
    demand(root is not None and all(evaluate(root,x) == y for x,y in enumerate(truth)), "recovery")
    for label in range(2):
        ref = direct_primes(truth, label)
        got = primes(root, label, size+1)
        demand(set(got) == ref and len(got) == len(ref), "prime list")
    D = n if forced_cap is None else forced_cap
    p = (learner.ClassPlan if classes else Plan)(root, n, D)
    t = p.write()
    count, depth = summary(t)
    demand(depth <= D and count <= 2**D, "output bound")
    if D == n:
        demand(all(predict(t, x) == y for x, y in enumerate(truth)), "ordinary semantics")
        demand(r <= rank(t) <= p.rank <= 7*r, "rank")
        if not classes:
            demand(rank(t) == p.rank, "exact rank of plan")
    else:
        for mask, val, y in leaves(t):
            if mask.bit_count() < D:
                demand(all(yy == y for x, yy in enumerate(truth) if x & mask == val), "early label")
        demand(rank(t) <= p.rank <= 7*r, "capped rank")
    out['trials'] += 1
    out['inputs'] += len(truth)
    out['membership_queries'] += calls
    out['single'] += stats['single']
    out['sink'] += stats['sink']
    out['updates'] += stats['lessons']
    if classes:
        out['classes_'+str(stats['classes'])] += 1
        out['exchanges'] += stats['exchanges']
        out['holes'] += stats['holes']
        for u in postorder(root):
            if isinstance(u, Op):
                demand(len(u.table.groups) <= stats['classes'], 'class count')
    elif counts:
        out['budget_'+str(stats['budget'])] += 1
        out['swaps'] += stats['swaps']
        for u in postorder(root):
            if isinstance(u, Op):
                demand(u.table.k <= 2*stats['budget'], 'exception count')
                u.table.checked(len(u.children))
    else:
        out['arity_'+str(stats['width'])] += 1
    out['max_rank_excess'] = max(out['max_rank_excess'], p.rank-r)
    out['max_leaves'] = max(out['max_leaves'], count)
    out['max_states'] = max(out['max_states'],len(p.cache))


def sweep(n, start, stop, counts=False, classes=False):
    out = Counter(n=n)
    for ix, v in enumerate(functions(n)):
        if ix < start:
            continue
        if stop is not None and ix >= stop:
            break
        try:
            check(n, tuple(v >> x & 1 for x in range(1 << n)), out, counts=counts, classes=classes)
        except Exception as error:
            raise ValueError((n, ix, v)) from error
    return dict(out)


def composed(trials, seed=20261220, counts=False, classes=False):
    # Variable permutations, irrelevant variables, constants, lists, nested gates.
    rng = Random(seed)
    out = Counter()
    for _ in range(trials):
        n = rng.randint(5, 9)
        pool = [1 << i for i in rng.sample(range(n), rng.randint(4,n))]
        while len(pool)>1:
            k = rng.randint(2, min(4,len(pool)))
            threshold = rng.randint(1,k)
            table = sum(1 << x for x in range(1<<k) if x.bit_count()>=threshold)
            if k == 4 and rng.randrange(2):
                table = sum(1 << x for x in range(16) if any(x & m == m for m in (3,5,10)))
            rng.shuffle(pool)
            pool[-k:] = [Op(tuple(pool[-k:]), table)]
        v = tuple(evaluate(pool[0],x) for x in range(1<<n))
        check(n,v,out,counts=counts,classes=classes)
        check(n,v,out, rng.randint(1,n-1), counts=counts,classes=classes)
    return dict(out)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--dimension', type=int, choices=range(6))
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    p.add_argument('--composed', type=int)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--counts', action='store_true')
    mode.add_argument('--classes', action='store_true')
    args = p.parse_args()
    if args.composed is not None:
        print(json.dumps(composed(args.composed,counts=args.counts,classes=args.classes),sort_keys=True))
    else:
        for n in (range(6) if args.dimension is None else [args.dimension]):
            print(json.dumps(sweep(n,args.start,args.stop,counts=args.counts,classes=args.classes),sort_keys=True),flush=True)
