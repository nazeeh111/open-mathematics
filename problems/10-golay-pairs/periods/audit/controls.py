#!/usr/bin/env python3
"""Small direct tests of the residue shortcut, orientations and signed folds."""
from collections import Counter, defaultdict
from itertools import combinations, product


def check(condition):
    if not condition:
        raise ArithmeticError('control failed')


def special_residue():
    # Work in the subgroup of ten sites after dividing by 17. Include
    # every colouring, with no restrictions from the shape classification.
    count = Counter()
    both = Counter()
    for five in combinations(range(10), 5):
        for size in (3, 4):
            for large in combinations(five, size):
                parity = Counter((x-y) % 10 for x in five for y in five
                                 if x != y and (x in large) == (y in large))
                if any(c % 2 for c in parity.values()):
                    continue
                count[size] += 1
                # Two shifts of a common orientation cannot partition.
                for u in range(10):
                    check(any((x+u) % 10 in five for x in five))
                    if all((u-x) % 10 not in five for x in five):
                        both[size] += 1
    check(all(count[p] > 0 and both[p] > 0 for p in (3,4)))
    print('Same-orientation partitions absent for all admissible colourings in Z/10')
    print('Colourings by larger part', dict(count))
    print('Opposite-orientation partitions including shifts', dict(both))


def lag(row):
    return tuple(sum(a*b for a,b in zip(row, row[j:])) for j in range(1,len(row)))


def support(row):
    return {i for i,x in enumerate(row) if x}


def convolution(a,b):
    values = Counter(x+y for x in a for y in b)
    return {k for k in values if values[k] % 2}


def signed_norm(rows,k,sigma):
    result = [0]*k
    for row in rows:
        sites = support(row)
        # At most one contribution in each row per folded position.
        check(len({a % k for a in sites}) == len(sites))
        for a in sites:
            for b in sites:
                q,r = divmod(a-b,k)
                result[r] += row[a]*row[b]*(sigma if q % 2 else 1)
    return result


def length_ten():
    n = 10
    sites = set(range(n))
    candidates = defaultdict(list)
    for row in product((-1,1), repeat=n):
        candidates[lag(row)].append(row)
    count = folds = 0
    for c, words in candidates.items():
        for x,y in product(words, candidates.get(tuple(-i for i in c), ())):
            count += 1
            s = {i for i in sites if x[i] == y[i]}
            t = {i for i in sites if x[i] == y[n-1-i]}
            check(sites - s == {n-1-i for i in s})
            check(sites - t == {n-1-i for i in t})
            check(convolution(s,t) == (convolution(sites,s & t) ^ {n-1}))
            a = tuple((u+v)//2 for u,v in zip(x,y))
            b = tuple((u-v)//2 for u,v in zip(x,y))
            g = tuple((u-v)//2 for u,v in zip(a,b[::-1]))
            h = tuple((u+v)//2 for u,v in zip(b,a[::-1]))
            check(lag(g) == tuple(-i for i in lag(h)))
            check(sum(v*v for v in g+h) == 5)
            # G=H A for A=1 or G=H^perp B for B=z^(n-1).
            for p,q in ((g,h), (h[::-1],tuple(-v for v in g[::-1]))):
                check(support(p) <= s and support(q).isdisjoint(s))
                occupied = support(p) | support(q)
                check(len(occupied) == 5 and sites-occupied == {n-1-i for i in occupied})
                for k in range(n-3,2*n-1):
                    for sigma in (-1,1):
                        check(signed_norm((p,q),k,sigma) == [5] + [0]*(k-1))
                        folds += 1
    check(count > 0)
    print('Length 10 ordered pairs from all binary lag equations', count)
    print('Signed norm tests with both factor orientations, periods 7 through 18', folds)


if __name__ == '__main__':
    special_residue()
    length_ten()
