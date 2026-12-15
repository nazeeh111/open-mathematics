"""Independent checks of the interval hypotheses, including idle actors."""
from itertools import permutations
from math import comb
from intervals import antichains, target

if not __debug__:
    raise SystemExit("assertions required")


def split(p):
    seen = set()
    mask = []
    for i, j in enumerate(p):
        if i == j or i in seen:
            continue
        s, v = 0, i
        while v not in seen:
            seen.add(v)
            s |= 1 << v
            v = p[v]
        mask.append(s)
    return tuple(mask)


def reach(n, word):
    # Time-ordered reach must equal the ordinary graph components.
    past = [1 << i for i in range(n)]
    for layer in word[::-1]:
        past = [s | sum(mask for mask in layer if mask & s) for s in past]
    return all(s.bit_count().bit_count() == 1 and
               all(past[i] == s for i in range(n) if s >> i & 1)
               for s in past)


def cost(word):
    return sum(q.bit_count() for layer in word for q in layer)


def positive_at_one(poly):
    return all(sum(c*comb(i,j) for i,c in enumerate(poly)) >= 0
               for j in range(len(poly)))


def sizes(n, layers):
    ids = list(range(n))
    for step in layers:
        for mask in step:
            labels = {ids[i] for i in range(n) if mask >> i & 1}
            ids = [min(labels) if u in labels else u for u in ids]
    return tuple(ids.count(i) for i in ids)


def check(n, ref, slope, word):
    score = antichains(n,word)
    w = cost(word)
    assert positive_at_one([(n+w)*x-n*n*y for x,y in zip(ref,score)])
    tests = 0
    for j in range(len(word)):
        a = word[:j]
        if j and not all(x < y for x,y in zip(sizes(n,a),sizes(n,word[:j+1]))):
            continue
        prev = antichains(n,a)
        assert positive_at_one([(w-cost(a))*d - n*(x-y)
                                for d,x,y in zip(slope,score,prev)])
        tests += 1
    return tests


def four():
    n = 4
    ids = range(n)
    layers = [(p,split(p)) for p in permutations(ids) if p != tuple(ids)]
    count = equal = prefixes = 0

    def visit(partners, seen, word):
        nonlocal count, equal, prefixes
        count += 1
        prefixes += check(n,target(n),(0,2,1),word)
        h = (len(word) == 3 and all(len(t) == 2 for t in word)
             and set(word[0]) == set(word[2]))
        assert (antichains(4,word) == target(4)) == h
        equal += h
        for p, layer in layers:
            new = tuple(partners[t] for t in p)
            edges = {(i,new[i]) for i in ids if p[i] != i}
            if not edges.isdisjoint(seen):
                continue
            extended = word+(layer,)
            if all(reach(n,extended[j:]) for j in range(len(extended))):
                visit(new,seen | edges,extended)

    visit(tuple(ids),{(i,i) for i in ids},())
    assert (count,equal,prefixes) == (274,6,465)
    print("admissible order-four histories, equality, prefix tests",count,equal,prefixes)


def interleavings():
    low = [(3,12),(5,10),(3,12)]
    high = [tuple(m << 4 for m in row) for row in low]

    def join(a,b):
        if not a and not b:
            yield ()
        for i,j in ((1,1),(1,0),(0,1)):
            if i <= len(a) and j <= len(b):
                e = (a[0] if i else ())+(b[0] if j else ())
                for rest in join(a[i:],b[j:]):
                    yield (e,)+rest

    def admissible(w):
        return all(reach(8,w[i:j]) for j in range(1,len(w)+1) for i in range(j))

    center = (17,34,68,136)
    candidates = list(join(low,high))
    kept = [w for w in candidates if admissible(w+(center,))]
    assert (len(candidates),len(kept)) == (63,3)
    tests = 0
    for left in kept:
        for right in kept:
            w = left+(center,)+right[::-1]
            assert admissible(w) and antichains(8,w) == target(8)
            for j in range(1,len(w)+1):
                for i in range(j):
                    for block in (w[i:j], w[i:j][::-1]):
                        tests += check(8,target(8),(0,4,18,16,4),block)
    print("order-eight interleavings, retained per side, prefix/suffix tests",
          len(candidates),len(kept),tests)


def nonexample():
    a,b = (3,12,48,192),(5,10,80,160)
    c = (17,66,36,136)
    w = (a,b,a,c,a,b,a)
    assert reach(8,w) and not reach(8,(a,c))
    assert antichains(8,(a,c)) == (1,8,20,16,2)
    assert antichains(8,w) == (1,28,110,92,19)
    print("connected interval without complete reach",antichains(8,(a,c)),
          "full schedule",sum(antichains(8,w)))


if __name__ == "__main__":
    four()
    interleavings()
    nonexample()
