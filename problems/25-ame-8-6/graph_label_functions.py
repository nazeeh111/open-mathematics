"""Exhaust all displacements modulo constant shifts and domain translations."""
from itertools import product
from collections import Counter
from graph_label_erasure import points, base, offset, test
from graph_label_components import components, difference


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
        multiplicities=Counter(difference(a,b) for a in labels for b in labels if a!=b)
        unique=min(multiplicities.values())==1
        counts[disconnected,correctable,unique]+=len(group)
    assert len(seen)==6561
    return representatives,counts

if __name__=='__main__':
    reps,counts=classify()
    assert reps == 753
    assert sum(n for (disc,_,_),n in counts.items() if disc) == 162
    assert sum(n for (_,k,_),n in counts.items() if k==28) == 4410
    assert sum(n for (_,_,unique),n in counts.items() if unique) == 3402
    assert sum(n for (disc,k,unique),n in counts.items() if not disc and k<28 and not unique) == 729
    print(reps,sorted(counts.items()))
