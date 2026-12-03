"""Classify the balanced-cut tests for logical two-qutrit stabilizer inputs."""
from collections import Counter
from itertools import combinations, product
from trit_six import dot, logical_supports


def classify(support):
    labels = list(product(range(3), repeat=4))
    planes = set()
    for a,b in combinations(labels[1:],2):
        if dot(a[:2],b[2:]) != dot(a[2:],b[:2]):
            continue
        span = frozenset(tuple((s*x+t*y)%3 for x,y in zip(a,b))
                         for s,t in product(range(3),repeat=2))
        if len(span)==9:
            planes.add(span)
    assert len(planes)==40
    groups = [set(l for l,masks in support.items() if any(m & ~s == 0 for m in masks))
              for s in range(256) if s.bit_count()==4]
    return Counter(tuple(sum(len(p & g)==k for g in groups) for k in (1,3,9))
                   for p in planes)

if __name__=='__main__':
    profiles = classify(logical_supports())
    assert min(b+c for _,b,c in profiles) == 10
    assert profiles[24,40,6] == 1 and sum(profiles.values()) == 40
    print(sorted(profiles.items()))
