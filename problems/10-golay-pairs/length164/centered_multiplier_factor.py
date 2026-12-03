"""Independent unrestricted-second-selector check at 164 by primitive factors."""
from collections import Counter
import json

from centered_multiplier import CASES, choices, classify, product, regular_masks, solve
from even_factors import gcd, quotient


def partners(n,s):
    j=(1<<n)-1
    q=gcd(s,j)
    p=quotient(j,q)
    a=quotient(s,q)
    e=q.bit_length()-1
    assert e>=1 and not q.bit_count()%2
    g0=1|((q>>(e//2+1)<<(e//2+1))^(1<<e))
    t0=product(p,g0)
    target=product(a,g0)^(s&t0)
    steps=[(1<<i)|(1<<(e-i)) for i in range(1,e//2+1)]
    columns=[product(a,w)^(s&product(p,w)) for w in steps]
    for word in solve(columns,target):
        g=g0
        while word:
            g^=steps[(word&-word).bit_length()-1]
            word&=word-1
        yield product(p,g)


def run():
    n=164
    s,steps=choices(n,*CASES[n])
    regular=regular_masks(n)
    counts=Counter()
    for i in range(1<<len(steps)):
        if i: s^=steps[(i&-i).bit_length()-1]
        counts["first_selectors"]+=1
        if s in regular:
            counts["regular_first"]+=1
            continue
        found=False
        for t in partners(n,s):
            found=True
            counts["partners"]+=1
            if t in regular:
                counts["regular_second"]+=1
                continue
            status,_=classify(n,s,t,12)
            counts[status]+=1
        if found: counts["feasible_first"]+=1
    print(json.dumps(dict(counts),sort_keys=True))


if __name__=="__main__":
    run()
