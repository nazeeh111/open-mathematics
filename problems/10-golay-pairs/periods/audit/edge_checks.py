#!/usr/bin/env python3
"""Exercise all 16 shortfalls, including odd fixed orbits and deep overlaps."""
import collections
import time

from verify import fold, flip, lifts, insist


def formula(v):
    b = 170-len(v)
    if (b%2 and not v[b//2]) or v[:b] != v[:b][::-1]:
        return
    for i in range(1 << ((b+1)//2)):
        low = bytearray(v[:85])
        for j in range((b+1)//2):
            low[j] = (i >> j) & 1
        for j in range(b//2):
            low[b-1-j] = 1 ^ low[j] ^ v[j]
        yield bytes(low) + flip(low[::-1])


def test_lifts():
    examined = fixed = 0
    for k in range(151,167):
        b = 170-k
        low = bytes((((i+3)*k) ^ (7*i*i+11)) % 13 < 6 for i in range(85))
        original = low + flip(low[::-1])
        v = fold(original,k)
        left = set(lifts(v,170))
        right = set(formula(v))
        insist(left == right and len(left) == 2**((b+1)//2) and original in left)
        examined += len(left)
        broken = bytearray(v)
        broken[b//2] ^= 1
        if b%2:
            insist(v[b//2] == 1)
            fixed += 1
        insist(not list(lifts(broken,170)) and not list(formula(broken)))
    print('synthetic length 170', examined, 'lifts, fixed orbits', fixed,
          'inconsistent projections rejected', 16)


def test_charges():
    steps = internal = charged = 0
    deepest = 0
    for k in range(151,167):
        b = 170-k
        for tile in ((0,1,2,3,5),(0,7,14,2,16)):
            counts = collections.Counter()
            accrued = 0
            for x in range(k):
                sites = [(x+a)%k for a in tile]
                freq = collections.Counter(min(r,(169-r)%k) for r in sites if r>=b)
                increment = sum((h==2) or ((h==1) and (counts[q]%2)) for q,h in freq.items())
                internal += sum(h==2 for h in freq.values())
                charged += sum(h==1 and counts[q]%2==1 for q,h in freq.items())
                doubled = counts.copy()
                doubled.update(freq)
                doubled.update(freq)
                insist(sum(i//2 for i in doubled.values()) == accrued + sum(freq.values()))
                counts.update(freq)
                accrued += increment
                insist(sum(i//2 for i in counts.values()) == accrued)
                deepest = max(deepest, max(counts.values(), default=0))
                steps += 1
            insist(set(counts.values())=={10})
    insist(internal and charged and deepest==10)
    print('prefixes checked',steps,'internal doubles',internal,
          'charged singles',charged,'maximum multiplicity',deepest)


if __name__ == '__main__':
    t = time.process_time()
    test_lifts()
    test_charges()
    print('cpu',time.process_time()-t)

