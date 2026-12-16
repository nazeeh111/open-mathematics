"""Test the span conditions on the two prime basin certificates.

Ranks increase with the score. For arbitrary orders an interval with
no decreasing candidate corresponds to a chain of closed prefixes.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions")

NAMES = Path(__file__).resolve().parent
data = run_path(str(NAMES/"separator-side-check.py"))["data"]


def span(a, b, i, j):
    return max(0,min(b,j)-max(a,i))


def matching(arcs,z):
    # Augment a matching across the cut and recover a vertex cover of
    # the same cardinality by alternating reachability.
    rows = {}
    for x,y,_ in arcs:
        if x<=z<y:
            rows.setdefault(x,[]).append(y)
    pre = {}
    def augment(x,seen):
        if x in seen:
            return False
        seen.add(x)
        for y in rows[x]:
            if y not in pre or augment(pre[y],seen):
                pre[y]=x
                return True
        return False
    for x in rows:
        augment(x,set())
    assert len(set(pre.values()))==len(pre)
    assert all(y in rows[x] for y,x in pre.items())
    reach = set(rows)-set(pre.values())
    for _ in range(len(rows)):
        reach |= {pre[y] for x in reach for y in rows[x] if y in pre}
    cols = {y for x in reach for y in rows[x]}
    assert len(rows)-len(reach)+len(cols)==len(pre)
    return len(pre)


def census(g, changes):
    n = len(g)
    ranks = sorted(range(n),key=lambda i:(g[i].bit_count(),i))
    pos = [ranks.index(i) for i in range(n)]
    asc = [(pos[x],pos[y],v) for (x,y),v in changes.items() if pos[x]<pos[y]]
    cuts = [sum(x<=z<y for x,y,_ in asc) for z in range(-1,n)]
    match = [matching(asc,z) for z in range(-1,n)]
    counts = [0]*6
    best = []
    for a,b in combinations(range(n),2):
        length = b-a
        meet = [(x,y) for x,y,_ in asc if x<=b and y>=a]
        if not any(x<=a and y>=b for x,y in meet):
            continue
        q = max(cuts[a:b+2])
        d = max(Counter(t for e in meet for t in e).values())
        assert q>=1 and 1<=d<=2*q
        mu = max(match[a:b+2])
        h = max(mu,(d+1)//2)
        assert 1<=h<=q
        score = Fraction(length,d)
        f = [z for x,y,z in asc if span(a,b,x,y)>0]
        early = [z for x,y,z in asc if 8*span(a,b,x,y)>=length]
        maximum = [z for x,y,z in asc if x<=a and y>=b]
        counts[0] += 1
        for i,u in enumerate((f,early,maximum)):
            counts[i+1] += min(u)>=0
        counts[4] += sum(f)>=0
        counts[5] += sum(early)>=0
        best.append((score,a,b,d,q,mu,h,len(f),sum(v<0 for v in f),sum(f)))
    peak=max(z[0] for z in best)
    print("score order",*ranks)
    print("backward arcs",len(asc),"intervals",counts[0],"no decrease for positive, eighth, full",*counts[1:4],
          "nonnegative sums for positive, eighth",*counts[4:])
    for z in best:
        if z[0]==peak:
            print("largest ratio",peak,"a b d q mu h candidates decreasing sum",*z[1:])


def arbitrary(g,changes):
    n=len(g)
    # Out-closures in the directed graph of strict decreases.
    reach=[{i} for i in range(n)]
    for (i,j),value in changes.items():
        if value<0:
            reach[i].add(j)
    for k in range(n):
        for i in range(n):
            if k in reach[i]:
                reach[i] |= reach[k]
    parts=sorted(set(tuple(j for j in sorted(h) if i in reach[j])
                     for i,h in enumerate(reach)))
    assert sum(map(len,parts))==n
    singles=[a for a, in (p for p in parts if len(p)==1)]
    assert singles==[0,1,2]
    closed=set()
    for mask in range(1,(1<<len(parts))-1):
        z=frozenset(x for i,c in enumerate(parts) if mask>>i&1 for x in c)
        if all(reach[x]<=z for x in z):
            closed.add(z)
    print("components",*parts,"proper nonempty closed sets",len(closed))
    results=[]
    for t in range(len(singles)+1):
        chains=orders=0
        for L in closed:
            for word in permutations([i for i in singles if i not in L],t):
                R=L
                for r in word:
                    R=R|{r}
                    if R not in closed:
                        break
                else:
                    U=set(range(n))-R
                    # I starts at the last rank of L, ends at the first of U.
                    # Some single backward arc must cover all of I.
                    if not any(g[i]>>j&1 for i in L for j in U):
                        continue
                    assert all(changes[i,j]>=0 for i in L for j in U if g[i]>>j&1)
                    chains+=1
                    orders+=factorial(len(L))*factorial(len(U))
                    witness=sorted(L)+list(word)+sorted(U)
                    results.append((t+1,witness,len(L)-1,len(R)))
        print("length",t+1,"bad chains",chains,"order and interval pairs",orders)
    length,order,a,b=max(results)
    failed=[(i,j,changes[i,j]) for x,i in enumerate(order) for y,j in enumerate(order)
            if x<y and span(a,b,x,y)>0 and (i,j) in changes]
    assert failed and min(z for _,_,z in failed)>=0 and length==b-a
    print("longest failure",length,"interval",a,b,"order",*order)
    print("candidates",len(failed),"least change",min(z for _,_,z in failed))


if __name__=="__main__":
    for n in (18,27):
        g,total,c=data(n)
        assert all(g[i]>>j&1 for i,j in c)
        assert len(c)==n*(n-1)//2
        print("order",n,"original",total,"decreasing",sum(v<0 for v in c.values()))
        census(g,c)
        arbitrary(g,c)
