"""Exhaust all displacements modulo constant shifts and domain translations."""
from itertools import product
from collections import Counter
from graph_label_erasure import points, base, offset, test
from graph_label_components import components


def orbit(f):
    translations=set()
    for a,b in points:
        g=[f[3*((x+a)%3)+(y+b)%3] for x,y in points]
        translations.add(tuple((v-g[0])%3 for v in g))
    return translations


def classify():
    seen=set()
    counts=Counter()
    representatives=0
    for tail in product(range(3),repeat=8):
        f=(0,)+tail
        if f in seen:
            continue
        group=orbit(f)
        assert group.isdisjoint(seen)
        seen.update(group)
        representatives+=1
        labels=[tuple((a+k*h)%3 for a,h in zip(t,offset)) for t,k in zip(base,f)]
        disconnected=len(components(labels))>1
        correctable=test(f)[0]
        counts[disconnected,correctable]+=len(group)
    assert len(seen)==6561
    return representatives,counts

if __name__=='__main__':
    reps,counts=classify()
    assert reps == 753
    assert sum(n for (disconnected,_),n in counts.items() if disconnected) == 162
    assert counts[False,28] == 4410 and counts[True,28] == 0
    assert sum(n for (disconnected,k),n in counts.items() if not disconnected and k<28) == 1989
    print(reps,sorted(counts.items()))
