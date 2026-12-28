"""Exact finite tests and replayable examples for the hidden-control search."""
from fractions import Fraction as Q
from itertools import combinations
import json
from random import Random

from learner import Plan, Search, bound, describe, examples, queries


def predict_plain(tree, word):
    seen = 0
    while not isinstance(tree, bool):
        i,zero,one = tree
        assert i > 0 and i & (i-1) == 0 and i&seen == 0
        seen |= i
        tree = (zero,one)[int(word & i != 0)]
    return tree


def tally(fun, n, tree):
    loaded = json.loads(json.dumps(tree))
    return sum(bool(fun(x)) != predict_plain(loaded,x) for x in range(1<<n))


def cube(d=3):
    edges = [(x,x|1<<i) for x in range(1<<d) for i in range(d) if not x>>i&1]
    masks = [sum(1<<j for j,e in enumerate(edges) if i in e) for i in range(1<<d)]
    return edges, masks


def cube_tests():
    edges, stars = cube()
    n = len(edges)
    oracle = lambda x: sum(x&s == s for s in stars) >= 2
    words = [oracle(x) for x in range(1<<n)]
    scores = [sum(words[x] != words[x^(1<<j)] for x in range(1<<n)) for j in range(n)]
    assert len(set(scores)) == 1
    primes = {a|b for a,b in combinations(stars,2)}
    assert len(primes) == 28
    assert all(value == any(x&p == p for p in primes) for x,value in enumerate(words))
    for s,t in ((0,1),(0,7)):
        x = stars[s] | stars[t]
        assert x.bit_count() == (5 if t == 1 else 6) and oracle(x)
        assert not any(oracle(x^(1<<j)) for j in range(n) if x>>j&1)
    survivors = []
    for mask in range(1,1<<n):
        met = [p for p in primes if p&mask]
        if all((a&mask)|(b&~mask) in primes for a in met for b in met):
            survivors.append(mask)
    assert set(survivors) == {1<<j for j in range(n)} | {(1<<n)-1}

    data = list(enumerate(words))
    # A finite choice of eta to exercise the trial rule on tied scores.
    cfg = Plan(n,8,Q(1,256),Q(2),Q(0),48,32,n,n,32)
    rng = Search(cfg,coins=Random(2813),cap=50000)
    tree, info = rng.run(data)
    assert tree is not None and tally(oracle,n,tree) == 0, (info, tree is None or tally(oracle,n,tree))
    assert info["trials"] > 0, (info, sum(words))
    # Run the actual clock and comparison thresholds on the complete population.
    full, full_info = Search(bound(n,8,Q(1,256)),coins=Random(378)).run(data)
    assert full is not None and tally(oracle,n,full) == 0
    assert Search(cfg,coins=Random(2813),cap=1).run(data)[0] is None
    return dict(bits=n, stars=stars, positives=sum(words), changes=scores,
                primes=len(primes), surviving_modules=survivors, full=full_info,
                pilot=info, errors=0, first_trial=list(rng.chosen[-1]))


def mixed(x):
    # Thresholds abc and cde overlap. The data rule can still read d or a.
    a,b,c,d,e,f,g,h,i,j = (x>>r&1 for r in (7,4,9,1,3,8,6,5,2,0))
    first, second = a and b and c, c and d and e
    left = (d or f) and (g or h) and (i or j)
    right = (a and i) or (b and j) or (f and g)
    return bool((first and second) or (first and left) or (second and right))


def sample_checks():
    out = []
    # The first test is true and the second is forced false by e.
    # Flipping d then changes the data answer at that same control setting.
    base = sum(1<<j for j in (7,4,9,6,2))
    assert not mixed(base) and mixed(base|2)
    for n, k, w, fun, seed in [(10,2,2,mixed,239),
                                (10,2,2,lambda x:mixed(x^177),240),
                                (12,4,1,lambda x:any((x>>i)&7==7 for i in (0,3,6,9)),78)]:
        data_rng = Random(seed)
        calls = 0
        def sample():
            nonlocal calls
            calls += 1
            x = data_rng.getrandbits(n)
            return x, fun(x)
        tree, info = examples(n,k,Q(1,8),sample,width=w,coins=Random(seed+1),
                              pilot=8192,rounds=4)
        errs = tally(fun,n,tree)
        assert info["pilot"] and calls==info["observations"]
        assert 8*errs <= 1<<n and describe(tree)["depth"]<=n
        out.append(dict(inputs=n, cost=k, width=w, seed=seed, info=info,
                        errors=errs, population=1<<n, tree=tree))
    return out


def fixed_tests():
    # The hidden bits are a and d of the six-bit rank example. All sections
    # are decision lists and hence have a one-bit forcing choice on every face.
    primes = (11,12,17,39)
    target = lambda x: any(x&p==p for p in primes)
    calls = []
    def label(x):
        calls.append(x)
        return target(x)
    table, info = queries(6,2,Q(1,8),12,label)
    assert calls == list(range(64))
    assert tally(target,6,table)==0
    for extra in ({"mean":2},{"mean":2,"hybrid":True}):
        another = []
        tree,_ = queries(6,2,Q(1,8),12,lambda x:another.append(x) or not target(x),**extra)
        assert another==calls and tally(lambda x:not target(x),6,tree)==0
    return dict(schedule=calls, fixed=info, tree=table, errors=0)


def stress():
    data = [(x,x==63) for x in range(64)]
    cfg = Plan(6,2,Q(1,128),Q(5),Q(0),24,2,6,6,2)
    success = rejects = timeouts = 0
    for seed in range(32):
        search = Search(cfg,coins=Random(seed),cap=3500)
        tree, info = search.run(data)
        rejects += info["rejected"]
        timeouts += info["timeouts"]
        if tree is not None:
            success += 1
            assert tally(lambda x:x==63,6,tree)==0
    assert rejects > 0 and success > 0
    bad = Plan(7,2,Q(1,128),Q(5),Q(0),24,2,7,7,2,1)
    fail, info = Search(bad,coins=Random(0),cap=400).run(
        (x,x.bit_count()>=4) for x in range(128))
    assert fail is None and info["units"] == 400 and info["timeouts"]
    # A finite check of prefix assembly on majority of three.
    batch = Plan(3,1,Q(1,16),Q(3,1),Q(0),32,2,3,3,2)
    test = Search(batch,batch=True)
    output, batch_info = test.run((x,x.bit_count()>=2) for x in range(8))
    assert output is not None and batch_info["trials"] and tally(lambda x:x.bit_count()>=2,3,output)==0
    return dict(rejected=rejects, nested_timeouts=timeouts, success=success,
                failed_instance=info, group=batch_info, group_choices=test.chosen,
                returned=output)


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("run without -O")
    print(json.dumps(dict(cube=cube_tests(), learned=sample_checks(),
                          fixed=fixed_tests(), stress=stress()),
                     sort_keys=True, indent=2))
