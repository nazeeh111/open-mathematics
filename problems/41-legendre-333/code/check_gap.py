"""Independent upper-distance test, only at length nine.

Enumerate the possible (A+B)/2 with one-norm at most three. No list
of marginal pairs or spectral keys from the larger census is used.
"""
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import gcd


def square(x):
    return sum(a*a for a in x)


def corr(x,s):
    return sum(x[i]*x[(i+s)%9] for i in range(9))


@cache
def triples(total,par):
    out=defaultdict(list)
    for a in range(-16-par[0],18,2):
        for b in range(-16-par[1],18,2):
            c=total-a-b
            e=a*a+b*b+c*c
            if c%2==par[2] and e<=296:
                out[e].append((a,b,c))
    return out


def count(i,j):
    x=[0]*9
    x[0]=-1
    x[i]+=1
    x[j]+=1
    parity=[tuple(1-a%2 for a in x[t::3]) for t in range(3)]
    en=297-square(x)
    coarse=223-square([sum(x[t::3]) for t in range(3)])
    key=[-37-corr(x,s) for s in (1,2,4)]
    n=0
    for a in range(-14,15):
        for b in range(-14,15):
            if square((a,b,-a-b))!=coarse:
                continue
            p,q,r=[triples(v,t) for v,t in zip((a,b,-a-b),parity)]
            for e,first in p.items():
                for f,second in q.items():
                    third=r.get(en-e-f)
                    if not third:
                        continue
                    for u in first:
                        for v in second:
                            for w in third:
                                y=[t for block in zip(u,v,w) for t in block]
                                n+=1
                                if all(corr(y,s)==m for s,m in zip((1,2,4),key)):
                                    raise ValueError(("unexpected pair",x,y))
    print(i,j,n)
    return n


if __name__=="__main__":
    # Move the single negative summand to zero. Cancellation is allowed.
    # All cases with a zero positive index cancel to a translated singleton.
    reps={(0,0)} | {min(tuple(sorted((u*i%9,u*j%9))) for u in range(9) if gcd(u,9)==1)
                    for i,j in combinations_with_replacement(range(1,9),2)}
    visits=sum(count(i,j) for i,j in sorted(reps))
    print(len(reps),"forms",visits,"tests, no solutions")
