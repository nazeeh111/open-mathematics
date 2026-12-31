#!/usr/bin/env python3
"""A stationary construction for any number of cycles. Pure integer checks."""
from collections import Counter, deque
from fractions import Fraction
from math import comb, gcd, lcm
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import transform, compose, apply_word, independent, eligible


def cycles(row):
    n = len(row)
    remaining = set(transform([row],'a'*n))
    C = []
    while remaining:
        x = min(remaining)
        c = []
        while x in remaining:
            c.append(x)
            remaining.remove(x)
            x = row[x]
        assert c and x == c[0]
        C.append(c)
    return C


def affine_basis(rows, terminal):
    """Build the affine hull of inverse tests through left extensions."""
    n = len(terminal)
    todo = deque([('', terminal)])
    vectors = {}
    keep = []
    while todo:
        w,f = todo.popleft()
        if not independent(f+[1],vectors):
            continue
        assert len(w) <= n
        keep.append(w)
        for letter, row in zip('ab',rows):
            todo.append((letter+w, [f[row[i]] for i in range(n)]))
    assert 0 < len(keep) <= n+1
    return keep


def stationarity(A):
    """Per-site weights, normalized to relatively prime positive integers."""
    k = len(A)
    assert all(t > 0 for v in A for t in v)
    B = [[Fraction(A[i][j]-(sum(A[j]) if i==j else 0)) for i in range(k)]
        for j in range(k-1)]
    for j in range(k-1):
        value = B[j][j]
        assert value
        B[j] = [x/value for x in B[j]]
        for i in range(k-1):
            if i!=j:
                B[i] = [x-B[i][j]*y for x,y in zip(B[i],B[j])]
    w = [-v[-1] for v in B] + [Fraction(1)]
    d = lcm(*(t.denominator for t in w))
    W = [int(t*d) for t in w]
    assert min(W)>0 and gcd(*W)==1
    for j in range(k):
        assert sum(A[i][j]*W[i] for i in range(k))==sum(A[j])*W[j]
    return W


def solve(rows, q, a):
    n = len(rows[0])
    char = 'ab'[a]
    p = char*n
    proj = transform(rows,p)
    C = cycles(rows[a])
    orbit = {x:i for i,c in enumerate(C) for x in c}
    R = sorted(orbit)
    r = len(R)
    if q not in R:
        assert q not in apply_word(rows,p)
        return dict(word=p,branch='tail')
    if r==1:
        w = p+next(c for c,row in zip('ab',rows) if row[q]!=q)
        assert q not in apply_word(rows,w)
        return dict(word=w,branch='one-state')
    U = Counter(affine_basis(rows,[int(y==q) for y in proj]))
    for x in R:
        words = {x:''}
        todo = deque([x])
        while todo:
            y = todo.popleft()
            for c,row in zip('ab',rows):
                if row[y] not in words:
                    words[row[y]] = words[y]+c
                    todo.append(row[y])
        assert len(words)==n
        for y in R:
            U[words[y]] += 1+(r if x==q else 0)
    N = sum(U.values())
    assert N <= 3*n*r and all(len(w)<=n for w in U)
    base = [(u,d,compose(transform(rows,u),proj)) for u,d in U.items()]
    # The same clock shift acts on all cycles. Sum independent offsets
    # but keep only multiplicities for the different resulting lengths.
    coeff = Counter({0:1})
    for cycle in C:
        new = Counter()
        for i,v in coeff.items():
            for j in range(len(cycle)):
                new[i+j] += v
        coeff = new
    G = [(char*i,w,transform(rows,char*i)) for i,w in sorted(coeff.items())]
    total = sum(coeff.values())
    for x in R:
        counts = Counter()
        for _,d,g in G:
            counts[g[x]] += d
        assert counts == {z:total//len(C[orbit[x]]) for z in C[orbit[x]]}
    A = [[0]*len(C) for _ in C]
    for u,d,h in base:
        for x in R:
            A[orbit[x]][orbit[h[x]]]+=d
    W = stationarity(A)
    assert max(W) <= (3*n**4)**(len(C)-1)
    weight = {x:W[orbit[x]] for x in R}
    K = weight[q]
    T = {q}
    word = ''
    trace = []
    profiles = set()
    while T:
        old = sum(weight[x] for x in T)
        if trace:
            assert all(orbit[x] != orbit[q] for x in T)
            profile = tuple(sum(x in T for x in c) for i,c in enumerate(C) if i!=orbit[q])
            assert sum(profile)==len(T) and profile not in profiles
            profiles.add(profile)
        assert T == {x for x in R if transform(rows,word)[x]==q}
        best, gsum, touch = None, 0, 0
        for u,d,h in base:
            for g,e,mapg in G:
                S = {x for x in R if mapg[h[x]] in T}
                w = sum(weight[x] for x in S)
                gsum += w*d*e
                touch += (q in S)*d*e
                key = w, len(u)+len(g), u, g
                if best is None or key < best[0]:
                    best = (key,S)
        assert gsum == N*total*old
        assert 3*n*touch>=N*total*len(T)
        (new,_,u,g),S = best
        assert new < old and q not in S
        assert (K-new)*3*n >= (K-old)*(3*n+len(T))
        trace.append(dict(size=len(T),mass=old,u=u,power=len(g)))
        word = u+p+g+word
        T = S
    answer = p+word
    assert q not in apply_word(rows,answer)
    assert len(answer) <= (1+3*len(trace))*n
    # Count distinct profiles and verify the large-support product bound.
    for h in range(1,n+1):
        steps = sum(t['size']>=h for t in trace[1:])
        d = len(C)-1
        assert sum(t['size']<h for t in trace[1:])<=comb(h+d-1,d)
        assert (3*n+h)**steps <= K*(3*n)**steps
    return dict(word=answer,branch='mixed',weights=W,cycles=C,trace=trace)


def run():
    examples = [
      ((1,0,3,2,0,5,5),(0,2,1,4,5,6,3)),
      ((4,1,5,5,5,0,1,0),(0,2,3,1,5,6,7,4)),
      ((5,21,20,15,8,12,7,4,19,20,21,9,14,3,13,9,21,21,21,9,0,17),
        tuple(i//3*3+(i+1)%3 for i in range(21))+(21,)),
    ]
    data = []
    for rows in examples:
        assert eligible(rows)
        q = 0 if len(rows[0])<20 else 21
        d = solve(rows,q,1)
        data.append(dict(rows=rows,target=q,**d))
    rng = Random(618)
    counts=Counter()
    lengths=Counter()
    for n in range(3,12):
        for _ in range(45):
            a = tuple(rng.randrange(n) for _ in range(n))
            b = list(range(n))
            rng.shuffle(b)
            b = tuple(b)
            if not eligible((a,b)):
                continue
            for j in range(2):
                for q in range(n):
                    result=solve((a,b),q,j)
                    k=len(cycles((a,b)[j]))
                    counts[k]+=1
                    lengths[k]=max(lengths[k],len(result['word']))
    return dict(examples=data,checked=dict(counts),max_lengths=dict(lengths))


if __name__=='__main__':
    assert __debug__
    print(json.dumps(run(),indent=2,sort_keys=True))
