"""Test invariant agreement folds using the general odd-half cubic lift."""
from collections import Counter
import json
from folded_lift import lift, parity_pairs


def run(p,h):
    c=(p-1)//2
    powers=set()
    j=1
    while j not in powers:
        powers.add(j)
        j=2*j%p
    assert h%p in powers
    seen=set()
    masks=[]
    for i in range(1,p):
        if i in seen:
            continue
        orbit=set()
        j=i
        while j not in orbit:
            orbit.add(j)
            j=h*j%p
        assert len(orbit)%2==1
        orbit |= {-v%p for v in orbit}
        seen.update(orbit)
        masks.append(sum(1<<((c+v)%p) for v in orbit))
    d=1<<c
    counts=Counter()
    survivors=[]
    for k in range(1<<len(masks)):
        if k:
            d^=masks[(k&-k).bit_length()-1]
        result=lift(p,d)
        if result is None:
            counts['nonunit']+=1
        elif not result[0]:
            counts['inconsistent']+=1
        else:
            counts['kernel_'+str(result[1])]+=1
            survivors.extend((hex(s),hex(t)) for s,t in parity_pairs(p,d))
    return dict(length=2*p,folds=1<<len(masks),counts=dict(sorted(counts.items())),survivors=survivors)


if __name__=='__main__':
    for p,h in [(101,87),(113,49)]:
        print(json.dumps(run(p,h)),flush=True)
