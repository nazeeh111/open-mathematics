"""Finite checks for schedule.py. Run with python3 -B check_schedule.py."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb
from random import Random
from local_lists import Sample, Stats, affordable, bits, fit, lists, predict


def tables(n, signed=False):
    """Increasing tables by comparing all immediate neighbors."""
    m = 1 << n
    seen = set()
    for a in range(1 << m):
        y = tuple((a >> i) & 1 for i in range(m))
        if any(y[x] > y[x|(1 << j)] for x in range(m) for j in range(n)):
            continue
        for flip in range(m if signed else 1):
            z = tuple(y[x^flip] for x in range(m))
            if z not in seen:
                seen.add(z)
                yield z


def optimum(n, labels):
    """Independent recurrence over sets of actual examples."""
    @lru_cache(None)
    def size(words):
        if all(labels[x] == labels[words[0]] for x in words):
            return 1
        value = len(words)
        for j in range(n):
            high = tuple(x for x in words if x & (1 << j))
            if high and len(high) < len(words):
                low = tuple(x for x in words if not x & (1 << j))
                value = min(value,size(low)+size(high))
        return value
    return size(tuple(range(1 << n)))


def counts(tree, pins=0):
    if type(tree) is int:
        assert tree in (0,1)
        return 1,0
    i, lo, hi = tree
    assert i.bit_count() == 1 and not pins & i
    p, a = counts(lo,pins|i)
    q, b = counts(hi,pins|i)
    return p+q, 1+max(a,b)


def stats_by_edges(n, labels, face):
    pins, values = face
    words = [x for x in range(1 << n) if x & pins == values]
    free = ((1 << n)-1)^pins
    I,J = {},{}
    for i in bits(free):
        piv = [x for x in words if labels[x] != labels[x^i]]
        I[i] = Q(len(piv),len(words))
        for j in bits((i-1) & free):
            diff = sum(1 if x & j else -1 for x in piv)
            J[i|j] = Q(abs(diff),len(words))
        if piv:
            fixed = sum(all(bool(x&j) == bool(piv[0]&j) for x in piv)
                        for j in bits(free^i))
            assert len(piv)*(1 << fixed) <= len(words)
    return Stats(Q(sum(labels[x] for x in words),len(words)),I,J)


def check_small(n, signed):
    cases = faces = reached = 0
    for y in tables(n,signed):
        sample = Sample(n,list(enumerate(y)))
        s = optimum(n,y)
        run = fit(sample,s,Q(1,16),40)
        assert run.loss == 0 and run.leaves == s
        assert counts(run.tree)[0] == run.leaves
        assert tuple(predict(run.tree,x) for x in range(1 << n)) == y
        assert len(run.prices) == 3**n
        for face in run.prices:
            data = sample.measure(face)
            assert data == stats_by_edges(n,y,face)
            pools = lists(data,8)
            for i,q in data.influences.items():
                if not q:
                    continue
                needed = i | sum(j for j in data.influences
                                 if i != j and 4*data.pairs[i|j] >= 3*q)
                assert any(needed & ~m == 0 for m in pools[1])
                reached += 1
            faces += 1
        cases += 1
    print(("unate" if signed else "increasing"),n,cases,
          "tables",faces,"faces",reached,"positive anchors")
    return cases


def layer(word):
    a, g = bool(word&3), (word&12)==12
    z = (word >> 4)&3
    b = z == 3 or z in (1,2) and bool(word & (32 << z))
    return int((a and b) or g)


def check_restarts():
    # Only lists with at most two names. A later question must use
    # a recomputed list. The original full-pool proof is unaffected.
    labels = tuple(map(layer,range(256)))
    sample = Sample(8,list(enumerate(labels)))
    assert optimum(8,labels) == 24
    s = 27  # A feasible witness under the diagnostic two-name cap.
    left = fit(sample,s,Q(1,16),48,all_names=False,max_pool=2)
    right = fit(sample,s,Q(1,16),56,all_names=False,max_pool=2)
    assert (left.loss,left.leaves) == (Q(5,64),15)
    assert (right.loss,right.leaves) == (0,s)
    for result in (left,right):
        mistakes = sum(predict(result.tree,x) != y for x,y in enumerate(labels))
        assert result.loss == Q(mistakes,256)
        assert counts(result.tree)[0] == result.leaves
        for face,cost in result.prices.items():
            assert cost == sum(t for _,t in result.trace(face))
    start = lists(sample.measure((0,0)),13,all_names=False,max_pool=2)
    initial = affordable(start,56,8)
    assert set(initial) == {4,8,12}
    assert any(pins & ~12 for pins,_ in right.prices)
    max_segments = max(len(right.trace(face)) for face in right.prices)
    assert max_segments >= 3
    print("restricted",len(left.prices),left.loss,left.leaves,
          "then",len(right.prices),right.loss,right.leaves,
          "leaves and up to",max_segments,"segments")


def check_overlap():
    # Four OR switches, two AND switches, four controls, five data names.
    # One omitted middle address makes all OR switches tie every data bit.
    m=4
    data = {z:1 << (10+j) for j,z in enumerate((3,5,6,9,10))}
    controls = (1 << m)-1
    def target(x):
        a = (x&15) != 0
        g = x&48 == 48
        z = (x >> 6)&controls
        b = z.bit_count() > 2 or bool(x & data.get(z,0))
        return int(g or (a and b))
    y = tuple(map(target, range(1 << 15)))
    truth = stats_by_edges(15,y,(0,0))
    pooled = Sample(15,list(enumerate(y))).measure((0,0))
    assert truth == pooled
    candidates = list(bits(15)) + list(data.values())
    assert all(truth.influences[i] == Q(45,1024) for i in candidates)
    intervals,anchors = lists(truth,16)
    assert all(all(i & pool for i in candidates)
               for pool in intervals if pool & 15)
    assert any((pool&15) == 15 and not (pool & sum(data.values())) for pool in anchors)
    print("collision",len(candidates),"names at",truth.influences[1],
          "minimum pool",min(p.bit_count() for p in anchors if (p&15)==15))


def check_random():
    # Exercise empirical counting on a nonuniform realization. This test
    # is smaller than the proof's sufficient worst-case sample bound.
    rng = Random(830)
    n=5
    def vote(x):
        return int((x ^ 5).bit_count() >= 3)
    examples = [(x,vote(x)) for x in (rng.randrange(32) for _ in range(4096))]
    r = fit(Sample(n,examples),20,Q(1,8),40)
    assert all(predict(r.tree,x) == vote(x) for x in range(32))
    assert counts(r.tree)[0] == r.leaves == 20
    print("empirical",len(examples),"draws",r.leaves,"leaves",r.loss,"estimated")


def check_layers():
    # Weighted counts avoid expanding exponentially many address bits.
    records = 0
    for m,b in product((2,4,8,16,32,64),(1,3,9,31,127)):
        pc = Q(comb(b-1,(b-1)//2),1 << (b-1))
        q = pc*Q(comb(m-1,m//2-1),1 << (m-1))
        assert q*q*(m*b) >= Q(1,16)
        w = 8*m
        rare = Q(1,1 << w)
        for p in (Q(0),Q(1,10),Q(1,2),Q(1)):
            a,g = [2*rare*((1-rare)/2 + rare*q2) for q2 in (1-p,p)]
            signal = (1-rare)**2 * Q(1,1 << m)
            assert min(a,g) >= rare/4
            assert max(a,g) < signal/2
            assert min(a,g) > 2*rare**2
            records += 1
    print("weighted switch checks",records)


if __name__ == '__main__':
    assert check_small(3,True) == 104
    assert check_small(4,False) == 168
    check_restarts()
    check_overlap()
    check_random()
    check_layers()
