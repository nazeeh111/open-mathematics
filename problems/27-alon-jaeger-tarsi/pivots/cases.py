"""Reproduce the projection tables and the marked-pair graph counts."""
from itertools import combinations
from math import comb
from collections import Counter


def partitions(n, d, start=1):
    if d == 1:
        if n >= start:
            yield (n,)
        return
    for i in range(start, n//d+1):
        for tail in partitions(n-i, d-1, i):
            yield (i,) + tail


def possible(p, k, distance=8, pencil=12):
    c = len(p) - k
    if sum(p[:c+1]) < distance:
        return False
    if k >= 2 and sum(p[:c+2]) < pencil:
        return False
    if k >= 5 and c >= 2 and sum(p[:c-2]) + p[c+3] + p[c+4] < distance:
        return False
    return True


def table(n=18, b=1, first=2):
    size = 2*n+b
    seen = Counter()
    count = 0
    for q in range(first, size//5):
        for h in range(q+1):
            d = size-5-5*q-h
            for a in range(1, min(n, 2+2*q+h)):
                k = n-a
                if d < k:
                    continue
                for p in partitions(size-a-h, d):
                    count += 1
                    if possible(p, k):
                        seen[q, h, a, p] += 1
    return count, seen


def extra18():
    count, seen = table()
    wanted = Counter((3, h, 7+h, (1,)*4+(2,)*(13-h)) for h in range(4))
    wanted[5, 5, 16, (8, 8)] = 1
    check(count == 11251 and seen == wanted, (count, seen-wanted, wanted-seen))
    print("Extra form, partitions", count, "survivors", len(seen))


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def order23():
    count, seen = table(23, 0, 3)
    lower = Counter()
    tail = Counter()
    for (q,h,a,p), value in seen.items():
        if q == 3:
            lower[h,a] += value
        else:
            tail[q,h,a,p] += value
    wanted = Counter()
    for h in range(5):
        d = 21-h
        wanted[4,h,8+h,(1,)*4+(2,)*(d-4)] = 1
        wanted[4,h,9+h,(1,)*5+(2,)*(d-5)] = 1
        wanted[4,h,9+h,(1,)*6+(2,)*(d-7)+(3,)] = 1
    for h in range(6):
        for end in [(5,), (3,4), (3,3,3)]:
            wanted[5,h,11+h,(2,)*(16-h-len(end))+end] = 1
    wanted[6,6,19,(4,4,4,4,5)] = 1
    check(count==45015, count)
    check(lower == {(h,7+h):v for h,v in enumerate((101,77,56,42))}, lower)
    check(tail == wanted, (tail-wanted,wanted-tail))
    print("Order 23, partitions", count, "survivors", len(seen),
          "by q", sorted(Counter(k[0] for k in seen).items()))


def graphs():
    points = range(6)
    edges = list(combinations(points,2))
    subsets = {d:list(combinations(points,d)) for d in range(3,7)}
    def pairs(s):
        return sum(1 << edges.index(e) for e in combinations(s,2))
    tests = {s:(pairs(s),[pairs(t) for t in combinations(s,3)])
             for d in (4,5,6) for s in subsets[d]}
    def needed(mask, s):
        block,triples = tests[s]
        return (block & mask).bit_count() + sum(not (t & mask) for t in triples)
    for r in (4,5):
        s = subsets[r][0]
        m = min(needed(x,s) for x in range(1<<len(edges)) if not x & ~pairs(s))
        check(m == 2*r-6, m)
    upper = {4:4,5:5,6:7}
    found = Counter()
    for x in range(1<<len(edges)):
        if not all(needed(x,s)<=upper[len(s)] for s in tests):
            continue
        triangles = [set(t) for t in subsets[3] if (pairs(t)&x)==pairs(t)]
        check(len(triangles)==2 and triangles[0].isdisjoint(triangles[1]), x)
        found[x.bit_count()] += 1
    check(found=={6:10,7:90},found)
    print("Graphs on six vertices", 2**comb(6,2), "survivors", sorted(found.items()))


if __name__ == "__main__":
    extra18()
    order23()
    graphs()
