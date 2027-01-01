"""Finite part of the sharp two-minimum estimate. No geometry software."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd


def check(ok,text):
    if not ok:
        raise ValueError(text)


def pairs():
    return [(i*i,j*j) for i in range(1,8) for j in range(1,8)
            if i*i+j*j<64 and gcd(i,j)==1]


def condition(n,p,q):
    return (n,p,q)==(4,3,3) or 9*(4*n-1)**4<=224**2*p*q


def all_subsets():
    # For each subset size and horizontal sum, minimize the vertical sum.
    state = {(0,1):1}
    for x,y in pairs():
        new = state.copy()
        for (s,p),q in state.items():
            key = s+1,p+2*x
            val = q+2*y
            new[key] = min(new.get(key,val),val)
        state = new
    for (s,p),q in state.items():
        # Include the two axes. The minimum can be the exception only
        # at s=1 and p=q=3. Test the next possible q as well.
        n = 2*s+2
        check(condition(n,p,q),(n,p,q))
        check(condition(n,p,q+1),(n,p,q+1))
    return len(state)


def orderings():
    # Sweep the rational parameter a^2/b^2. An active set only includes
    # entire tied groups, so it is a prefix of a neighboring open interval.
    pts = pairs()
    changes = {F(1)}
    for (x,y),(u,v) in combinations(pts,2):
        if x!=u and F(v-y,x-u)>1:
            changes.add(F(v-y,x-u))
    ts = sorted(changes)
    seen = set()
    tests = 0
    for lo,hi in zip(ts,ts[1:]+[ts[-1]+2],strict=True):
        t = (lo+hi)/2
        n,p,q = 2,1,1
        support = []
        for pair in [None,*sorted(pts,key=lambda e:e[0]*t+e[1])]:
            if pair is not None:
                n,p,q = n+2,p+2*pair[0],q+2*pair[1]
                support.append(pair)
            seen.add(frozenset(support))
            check(condition(n,p,q),(n,p,q))
            tests += 1
    return len(ts),tests,len(seen)


def verify():
    a = all_subsets()
    b = orderings()
    check((len(pairs()),a,b)==(29,5946,(55,1650,116)),"counts")
    return a,b


if __name__=="__main__":
    a,b = verify()
    print(f"Verified {a} minimum states. Independent check of {b[1]} prefixes",
          f"over {b[0]} intervals, giving {b[2]} different supports.")
