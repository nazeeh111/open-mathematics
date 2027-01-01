"""Small exact tests for the split scores and the robust address labels.

Run with Python 3.10+. No random draws or floating point comparisons.
The finite examples illustrate parts of the proof, not its asymptotics.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

from trees import bits, demand
from verify_pair_votes import emit


def table(n, function):
    """Count all pivotal upward edges, rejecting any decreasing edge."""
    f = [int(function(x)) for x in range(1 << n)]
    demand(set(f) == {0,1}, 'nonconstant Boolean function')
    pivot = [0]*n
    for x,y in enumerate(f):
        for i in bits(((1 << n)-1) ^ x):
            step = f[x | i] - y
            demand(step >= 0, 'decreasing edge')
            pivot[i.bit_length()-1] += step
    return f, pivot


def gate(x):
    for i in range(5):
        pair = (1 << ((i-1) % 5)) | (1 << ((i+1) % 5))
        if x & 31 in (pair, pair | (1 << i)):
            return (x >> (5+i)) & 1
    return (x & 31).bit_count() >= 3


def coefficients(f, signs):
    """Mobius inversion or unnormalized Walsh transform."""
    a = f.copy()
    i = 1
    while i < len(f):
        for x in range(len(f)):
            if not x & i:
                low, high = a[x], a[x | i]
                if signs:
                    a[x], a[x | i] = low+high, low-high
                else:
                    a[x | i] = high-low
        i *= 2
    # Check by rebuilding every function value, including the sign convention.
    nonzero = [(x,w) for x,w in enumerate(a) if w]
    for x,value in enumerate(f):
        if signs:
            seen = sum((-w if (x & y).bit_count() % 2 else w) for y,w in nonzero)
            demand(seen == value*len(f), 'Walsh inversion')
        else:
            demand(sum(w for y,w in nonzero if y & x == y) == value, 'Mobius inversion')
    return a


def down(terms):
    result = set()
    for s in terms:
        t = s
        while True:
            result.add(t)
            if not t:
                break
            t = (t-1) & s
    return result


def degree_check(weights):
    by_size = Counter()
    hits = Counter()
    for x,w in weights.items():
        size = x.bit_count()
        by_size[size] += w
        for i in bits(x):
            hits[size,i] += w
    for (size,i),w in hits.items():
        demand(6*w <= 5*by_size[size], 'bad degree fraction')
    return [by_size[i] for i in range(6)]


def five():
    f,pivot = table(10, gate)
    demand(sum(f) == 512 and min(pivot) >= 32, 'gate balance or influence')
    highest = {31} | {(31 ^ (1 << j)) | (1 << (5+j)) for j in range(5)}
    masks = down(highest)
    demand(len(masks) == 112, 'shadow')
    shape = degree_check(dict.fromkeys(masks,1))
    touch = [sum(bool(x & (1 << j)) for x in masks) for j in range(10)]
    demand(touch == [48]*5+[16]*5, 'shadow incidences')
    emit(name='gate', words=len(f), ones=sum(f), pivot=pivot,
         top=sorted(highest), shadow=shape, hits=touch)
    for signs in (False,True):
        a = coefficients(f, signs)
        for p in (0,2,3,5,7,11,13):
            if signs and p == 2:
                continue
            support = {x for x,c in enumerate(a) if (c % p if p else c)}
            demand({x for x in support if x.bit_count() >= 5} == highest, 'top degree')
            demand(down(support) == masks, 'field changed the shadow')
            counts = degree_check(dict.fromkeys(support,1))
            if not p:
                for power in range(1,6):
                    degree_check({x:abs(a[x])**power for x in support})
            emit(name='signs' if signs else 'bits', char=p, degree=counts)


def packet(z, data, t):
    if z.bit_count() != 2:
        return z.bit_count() > 2
    address = (3,5,6,9,10,12).index(z)
    if not address:
        return bool(data)
    return address <= t and ((data >> (address-1)) & 1)


def board():
    """Two copies of F and two packets. Count without a 2^35 loop."""
    _,pivot = table(10,gate)
    masks = down({31} | {(31 ^ (1 << j)) | (1 << (5+j)) for j in range(5)})
    middle = []
    means = []
    for width in (5,2):
        f,edges = table(4+width,lambda x: packet(x & 15, x >> 4, width))
        means.append(Fraction(sum(f),len(f)))
        middle.extend(Fraction(x,2*len(f)) for x in edges)
        for signs in (False,True):
            coefficients_here = coefficients(f,signs)
            a = abs(coefficients_here[-1])
            demand(a == 1, 'full packet term')
    # The two packets never occur together. The empty mask occurs in both.
    rest = set(range(512)) | {x << 9 for x in range(64)}
    demand(len(rest) == 575, 'wrong union size')
    pct = [Fraction(sum(x >> j & 1 for x in masks),112) for j in range(10)]*2
    pct.extend(Fraction(sum(x >> j & 1 for x in rest),575) for j in range(15))
    influence = [Fraction(t,512)*(1+means[j]-means[1-j])/2
                 for j in range(2) for t in pivot] + middle
    demand(min(pct[20:29]) == Fraction(256,575) > max(pct[:20]), 'packet ranking')
    demand(len(influence) == len(pct) == 35 and min(influence) > 0, 'dimensions')
    # Also check the formula for conditional influence directly by enumerating
    # the outer truth table and both independent packets.
    def outer(x):
        if (x & 3) in (0,3):
            return (x & 3) == 3
        if x & 1:
            return packet((x >> 2) & 15, (x >> 6) & 31, 5)
        return packet((x >> 11) & 15, (x >> 15) & 3, 2)
    vals,total = table(17,outer)
    direct = [Fraction(t*total[j],512*(1 << 16)) for j in range(2) for t in pivot]
    direct.extend(Fraction(t,1 << 16) for t in total[2:])
    demand(influence == direct, 'incorrect composition of pivotal edges')
    # Verify the outer shadow independently by enumerating every subset
    # of each maximal term, including both z blocks.
    for signs in (False,True):
        a = vals.copy()
        for j in range(17):
            i = 1 << j
            for x in range(1 << 17):
                if x & i:
                    lo,hi = a[x ^ i],a[x]
                    a[x ^ i],a[x] = (lo+hi,lo-hi) if signs else (lo,hi-lo)
        high = {3 | (511 << 2), 3 | (63 << 11)}
        demand(all(abs(a[x]) == 1 << (17-x.bit_count()) if signs else abs(a[x]) == 1
                   for x in high), 'missing maximal mask')
        full = down(high)
        demand(all(x in full for x,t in enumerate(a) if t), 'excess term')
        demand(full == {a | (x << 2) for a in range(4) for x in rest}, 'product shadow')
    emit(name='board', n=35, ones=sum(vals)*(1 << 18), words=1 << 35,
         masks=len(masks)**2*len(rest), influence=list(map(str,influence)),
         frequency=list(map(str,pct)))


def build(k, r, failures):
    """Choose each next column to minimize the expected number of
    parity checks with too few hits after random remaining columns.
    """
    n = k//2
    counts = [0] * (1 << r)
    result = []
    for step in range(n):
        left = n-step-1
        tail = [sum(comb(left,u) for u in range(min(left,failures-x)+1))
                for x in range(step+2)]

        def score(v):
            return sum(tail[counts[i]+((v & i).bit_count() % 2)]
                       for i in range(1,1 << r))

        v = min(range(1 << r),key=score)
        result.append(v)
        for i in range(1,1 << r):
            counts[i] += (v & i).bit_count() % 2
    demand(min(counts[1:]) > failures, 'a label can be erased')
    return result


def labels(k,r,a,failures):
    # Independently compute all reachable labels by fixed-size subset sums.
    cols = build(k,r,failures)
    marks = [z for y in cols for z in (y,0)] + [0]*(k%2)
    pins = 0
    missing = 0
    for j in range(failures+1):
        for chosen in combinations(range(k),j):
            free = [x for i,x in enumerate(marks) if i not in chosen]
            dp = [{0}]+[set() for _ in range(a)]
            for x in free:
                for idx in range(a,0,-1):
                    dp[idx].update(x ^ y for y in dp[idx-1])
            for assignment in product((0,1),repeat=j):
                pins += 1
                shift = 0
                for i,v in zip(chosen,assignment):
                    if v:
                        shift ^= marks[i]
                got = {shift ^ y for y in dp[a-sum(assignment)]}
                missing += (1 << r)-len(got)
    demand(not missing,'not robust under pins')
    emit(k=k,r=r,weight=a,pins=pins,columns=cols,missing=missing)


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('mode',choices=('gate','board','labels'))
    args = cli.parse_args()
    if args.mode == 'gate':
        five()
    elif args.mode == 'board':
        board()
    else:
        for inp in ((24,3,10,1),(32,4,14,2),(33,5,16,2)):
            labels(*inp)
