"""Exact marked-arc and layout tests on the two labelled prime examples.

Counts of cycles are decoded from the two original orbit tables.
The complete set of relevant prefixes for m <= 3 is found by removing
each three-vertex cover. The sign tests include every score tie order.
"""
from collections import Counter
from itertools import combinations, groupby, permutations
from math import factorial, prod
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions")

base = Path(__file__).resolve().parent
src = run_path(str(base/"span-basins.py"))
data, matching = src["data"], src["matching"]


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask-1


def lower3(rows):
    n = len(rows)
    whole = (1 << n)-1
    allowed = [set() for _ in range(n+1)]
    for triple in combinations(range(n),3):
        covered = sum(1 << i for i in triple)
        free = whole ^ covered
        # The nonempty closed sets of a tournament are the principal
        # reachability sets of the successive components.
        parts = {0}
        for root in bits(free):
            left, done = root, 0
            while left:
                t = left & -left
                done |= t
                left = (left | rows[t.bit_length()-1]) & free & ~done
            parts.add(done)
        assert free in parts
        for side in parts:
            assert all(rows[t.bit_length()-1] & free & ~side == 0 for t in bits(side))
            z = covered
            while True:
                low = side | z
                allowed[low.bit_count()].add(low)
                if not z:
                    break
                z = (z-1) & covered
    current = {0}
    for length in range(1,n+1):
        current = {m for m in allowed[length] if any(m ^ t in current for t in bits(m))}
        if not current:
            print("m <= 3 eligible prefix counts",*map(len,allowed))
            print("no nested prefixes at size",length)
            return length
    raise AssertionError("There is an order with all matchings of size at most three")


def discrepancy(word):
    best = present = 0
    for x in word:
        present = max(0,present+x)
        best = max(best,present)
    return best


def extremes(rows,groups,arc):
    x,y = arc
    def val(t,z):
        return 1 if t == z else 2 * ((rows[t] >> z) & 1)
    def diff(z):
        return val(y,z) - val(x,z)
    # State equals (largest sum over suffixes, largest sum over intervals)
    # after doubling the scores to count endpoint halves.
    table = Counter({(0,0):1})
    initial = []
    for group in groups:
        block = [diff(k) for k in group]
        initial.extend(block)
        updated = Counter()
        for w in permutations(block):
            for (tail,peak),number in table.items():
                t,b = tail,peak
                for v in w:
                    t = max(0,t+v)
                    b = max(b,t)
                updated[t,b] += number
        table = updated
    counts = Counter()
    for (_,b),num in table.items():
        counts[b] += num
    natural = discrepancy(initial)
    assert counts[natural] and sum(counts.values()) == prod(factorial(len(h)) for h in groups)
    # Separate interval check. Ties at a boundary can put only positive
    # terms there, with forced complete groups in between.
    best = 0
    for i,grp in enumerate(groups):
        v = sum(max(0,diff(k)) for k in grp)
        best = max(best,v)
        for follow in groups[i+1:]:
            best = max(best,v+sum(max(0,diff(k)) for k in follow))
            v += sum(diff(k) for k in follow)
    assert best == max(counts)
    return natural,min(counts),max(counts)


def check(n):
    g,total,change = data(n)
    score = [x.bit_count() for x in g]
    order = sorted(range(n),key=score.__getitem__)
    groups = [list(t) for _,t in groupby(order,key=score.__getitem__)]
    rank = {x:i for i,x in enumerate(order)}
    up = [(rank[x],rank[y],c) for (x,y),c in change.items() if rank[x]<rank[y]]
    assert len(change)==n*(n-1)//2
    assert all(g[x] >> y & 1 for x,y in change)
    m = max(matching(up,z) for z in range(n))
    assert m == 4
    gmax = max(y-x for x,y,_ in up)
    cw = max(sum(x<=z<y for x,y,_ in up) for z in range(n))
    ties = prod(factorial(len(h)) for h in groups)
    print("order",n,"cycles",total,"arcs",len(change),"decreasing",sum(v<0 for v in change.values()))
    print("labels",*order,"tie orders",ties)
    print("longest",gmax,"rises",len(up),"cutwidth",cw,"m",m)
    assert lower3(g)==(7 if n==18 else 4)
    print("longest in this order",*((order[x],order[y],v) for x,y,v in up if y-x==gmax))
    p = {e:extremes(g,groups,e) for e in change}
    mins = [e for e in p if change[e]<0]
    others = [e for e in p if change[e]>=0]
    for ids,title in ((mins,"decreasing"),(others,"nondecreasing")):
        print(title,"max 2p natural, lower, upper",*(max(p[e][j] for e in ids) for j in range(3)))
        print("natural histogram of 2p",sorted(Counter(p[e][0] for e in ids).items()))
    cutoff = max(p[e][2] for e in others)
    fixed = sorted(e for e in mins if p[e][1] > cutoff)
    print("strictly above all failures in every tie order",len(fixed))
    for e in fixed:
        print(*e,*p[e],change[e],total+change[e])
    print("nondecreasing witness for 2p upper",min(e for e in others if p[e][2]==cutoff))
    print("root",*((e,change[e],p[e]) for e in sorted(change) if max(e)<3))


def count(g):
    # Count each cycle from its least label and also count each simple
    # path, so the reversal identities below can be compared directly.
    n = len(g)
    paths = [[0]*n for _ in g]
    def walk(start,tail,used):
        paths[start][tail] += 1
        c = int(start==(used & -used).bit_length()-1 and g[tail]>>start & 1)
        for v in bits(g[tail] & ~used):
            c += walk(start,v.bit_length()-1,used|v)
        return c
    return sum(walk(i,i,1<<i) for i in range(n)),paths


def rooted(g):
    def walk(first,last,candidates):
        c = (g[last]>>first) & 1
        for t in bits(candidates & g[last]):
            c += walk(first,t.bit_length()-1,candidates ^ t)
        return c
    return sum(walk(i,i,(1<<len(g))-(2<<i)) for i in range(len(g)))


def prime_check(g):
    n = len(g)
    whole = (1<<n)-1
    for i,j in combinations(range(n),2):
        assert (g[i]>>j ^ g[j]>>i)&1
    for side in range(1,whole):
        beaten = [g[i] & side for i in range(n) if not side>>i & 1]
        assert any(beaten) and min(beaten)<side
        if side.bit_count()>1:
            assert any(0<a<side for a in beaten)


def failure(g):
    prime_check(g)
    n = len(g)
    total,path = count(g)
    assert rooted(g)==total
    order = sorted(range(n),key=lambda i:g[i].bit_count())
    print("prime control",n,"masks",*g,"score order",*order,"total",total)
    table = []
    for x,z in enumerate(g):
        for t in bits(z):
            y = t.bit_length()-1
            copy = g[:]
            copy[x] ^= t
            copy[y] ^= 1<<x
            new = rooted(copy)
            assert new-total==path[x][y]-path[y][x]-1
            p = discrepancy([2*((g[y]>>i & 1)-(g[x]>>i & 1))+(i==y)-(i==x)
                             for i in order])
            table.append((p,x,y,new))
    print("2p, tail, head, total after reversal")
    for row in sorted(table,reverse=True):
        print(*row)
    peak = max(table)[0]
    maxima = [new for p,x,y,new in table if p==peak]
    assert len(maxima)==1 and maxima[0]>total and min(t[-1] for t in table)<total


if __name__=="__main__":
    for size in (18,27):
        check(size)
    failure([202,60,177,100,105,193,134,26])
    failure([570,468,2017,1670,1996,1242,265,321,1577,226,707])
