"""Small exact tests on the project's batch and conditional estimators.

The map list has the required per-statistic majority directly. This fixture
does not use the stronger sufficient pair-collision criterion.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json

if not __debug__:
    raise RuntimeError('Run without -O so every assertion is checked.')

from batch import lift, observe, statistics
from by_rank import Limits, from_table, predict
from prefix import conditional_from_queries

def target(x):
    for j in range(4):
        if not (x >> j) & 1:
            return bool(j & 1)
    return bool((x >> 4).bit_count() & 1)

def controls():
    # Two even samples with different middle values. Identifying equal maps
    # or equal bucket words changes the requested statistic in each control.
    exact = tuple(range(4))
    collide = ((0,0), exact, exact)
    separate = ((0,1), exact, exact)
    parity = lambda x: x in (1,2)
    def features(rows):
        h, _ = observe(rows,parity)
        inf, label = statistics(h)
        return inf(1),label(0,0,True)
    assert features([collide,separate]) == (0,0)
    assert features([collide,separate,separate,separate]) == (1,Fraction(1,2))
    one = lambda x: bool(x & 1)
    def freq(words):
        h, _ = observe([((0,),words,(0,1))],one)
        return statistics(h)[1](0,0,True)
    assert freq((0,0,1)) == Fraction(1,3)
    assert freq((0,1)) == Fraction(1,2)
    return dict(lower_median=True, repeated_maps=True, repeated_words=True)

def exact_batch():
    # The complete hypotheses hold with zero collisions and zero nonempty
    # parity sums, including after repeating maps and every sampled word.
    hs = ((0,1,2),(2,0,1),(0,1,2))
    cube = tuple(range(8))
    base = cube + cube
    fn = lambda x: bool((x & 3).bit_count() & 1)
    ell = 5
    eps = Fraction(16,1 << ell)
    limits = Limits(3,2,eps)
    d, m = limits.depth, limits.width
    assert d == 3*(2+ell) and m == 1 + 32*d + (32*d)*(32*d-1)//2
    scale = 32*(1 << d)*(1 << ell)*m
    resolution = scale * 2*m*m
    s = resolution * len(cube)
    k = resolution * len(base)
    q = 2*m*m * len(base) * len(cube)
    assert k*len(cube) == s*len(base) == scale*q
    assert Fraction(q,k*len(cube)) == limits.tau
    assert all(4*(m+d)**2 * sum(h[i] == h[j] for h in hs) <= len(hs)
               for i,j in combinations(range(3),2))
    assert all(resolution * abs(sum((-1)**((y & p).bit_count()) for y in base)) <= len(base)
               for p in cube if p)
    tables,queries = observe(((h,base,cube) for h in hs),fn)
    assert queries == 8 and queries <= len(hs)*len(base)*(3+1)
    inf,label = statistics(tables)
    fit,log = from_table(limits,inf,label)
    assert fit is not None and log['rank'] <= 2
    assert all(predict(fit,x) == fn(x) for x in cube)
    local = Limits(3,1,eps)
    assert 1+local.depth <= d
    view = conditional_from_queries(tables)
    for z in (0,1):
        flip_scores,labels = view(1,z)
        assert flip_scores(2) == 1 and flip_scores(4) == 0
        assert k*len(cube)//2 > 2*q
        leaf,stats = from_table(local,flip_scores,labels)
        assert leaf is not None and stats['rank'] <= 1
        assert all(predict(leaf,x) == fn(x) for x in cube if (x & 1) == z)
    return dict(rank=log['rank'], terminal_faces=2, names_profile=m,
                distinct_queries=queries, query_bound=len(hs)*len(base)*(3+1),
                max_collision=0, max_parity=0)

def main():
    n = 9
    other = range(1 << (n - 1))
    base = (*other, 0)  # Deliberate extra occurrence
    assert Counter(base)[0] == 2
    beta = Fraction(max(abs(sum((-1)**((y & p).bit_count()) for y in base))
                        for p in other if p), len(base))
    assert beta == Fraction(1,257)
    maps = []
    for j, k in combinations(range(n), 2):
        h = list(range(n - 1))
        h.insert(k, j)
        maps.append(tuple(h))
    maps.extend(maps[:2])
    assert len(maps) == 38 and len(set(maps)) == 36
    names = set(range(4))
    v = 5   # the number of leaves when stopping at depth four
    cube = range(1 << n)
    tail = Fraction(sum(x & 7 == 7 for x in cube),len(cube))
    assert tail == Fraction(1,8)
    called = []
    def oracle(x):
        called.append(x)
        return target(x)
    tables, queries = observe(((h, base, other) for h in maps),oracle)
    assert queries == len(set(called)) == len(called)
    for h, freq, _ in tables:
        assert len(set(h)) == n - 1 and freq[0] == 2
    influence, joint = statistics(tables)
    view = conditional_from_queries(tables)
    lifts = [[lift(y,h) for y in base] for h in maps]
    labels = [[target(x) for x in row] for row in lifts]
    post = [[[target(lift(y ^ (1 << h[i]),h)) for y in base]
             for i in range(n)] for h in maps]
    counts = Counter()
    maxima = Counter()
    checked_sets = set()
    common_good = set(range(len(maps)))
    def verify(key, values, ideal, measured, needed, price):
        good = {l for l,h in enumerate(maps) if len({h[i] for i in needed}) == len(needed)}
        assert 2 * len(good) > len(maps)
        common_good.intersection_update(good)
        checked_sets.add(tuple(sorted(needed)))
        assert all(abs(values[l] - ideal) <= price for l in good)
        counts[key] += 1
        counts['good rows checked'] += len(good)
        maxima['bad rows'] = max(maxima['bad rows'], len(maps) - len(good))
        maxima[key] = max(maxima[key], abs(measured - ideal))
        ordered = sorted(values)
        assert measured == ordered[(len(values)-1)//2]
        assert abs(measured - ideal) <= price
        if ordered[18] != ordered[19]:
            counts['distinct middle values'] += 1
        if measured != ideal:
            counts['nonzero median errors'] += 1
    faces = [(0,0)] + [(1 << i,b << i) for i in range(n) for b in (0,1)]
    for pins,ones in faces:
        scale = 1 << pins.bit_count()
        cond_inf, cond_joint = view(pins,ones)
        needed = names | {i for i in range(n) if pins >> i & 1}
        for b in (False,True):
            values = [Fraction(sum(x & pins == ones and lab == b
                                   for x,lab in zip(xs,labs)),len(base))
                      for xs,labs in zip(lifts,labels)]
            ideal = Fraction(sum(x & pins == ones and target(x) == b for x in cube),len(cube))
            measured = joint(pins,ones,b)
            assert cond_joint(0,0,b) == scale * measured
            verify('joint',values,ideal,measured,needed,tail + v*beta)
        for i in range(n):
            if pins >> i & 1:
                assert cond_inf(1 << i) == 0
                continue
            values = [Fraction(sum(x & pins == ones and a != b
                                    for x,a,b in zip(xs,labs,row[i])),len(base))
                      for xs,labs,row in zip(lifts,labels,post)]
            ideal = Fraction(sum(x & pins == ones and target(x) != target(x ^ (1 << i))
                                 for x in cube),len(cube))
            measured = cond_inf(1 << i)/scale
            if not pins:
                assert influence(1 << i) == measured
            verify('edge',values,ideal,measured,needed | {i},2*tail + v*v*beta)
    assert not common_good
    assert counts['nonzero median errors'] > 0
    print(json.dumps(dict(complete_design=exact_batch(),controls=controls(),maps=len(maps), samples=len(base), unique_queries=queries,
                          common_good_rows=len(common_good), sets=len(checked_sets),
                          beta=str(beta),tail=str(tail),
                          joint_bound=str(tail + v*beta),edge_bound=str(2*tail + v*v*beta),
                          counts=dict(counts),maxima={k:str(a) for k,a in maxima.items()}),
                     sort_keys=True,indent=2))
if __name__ == "__main__":
    main()
