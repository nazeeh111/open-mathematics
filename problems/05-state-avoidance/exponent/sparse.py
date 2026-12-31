#!/usr/bin/env python3
"""Finite checks for the sparse deficiency bound. No third-party packages."""
from collections import Counter, deque
from fractions import Fraction
from math import ceil
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import transform, compose, apply_word, eligible
from mixed import cycles, affine_basis, stationarity


def paths(rows, x):
    words = {x: ''}
    queue = deque([x])
    while queue:
        z = queue.popleft()
        for c, row in zip('ab', rows):
            y = row[z]
            if y not in words:
                words[y] = words[z]+c
                queue.append(y)
    assert len(words)==len(rows[0])
    return words


def routes(rows, C, idx, x):
    """When a permutes Q, use at most c-1 occurrences of b."""
    seen = {idx[x]: ('',x)}
    todo = deque([idx[x]])
    while todo:
        i = todo.popleft()
        start, z = seen[i]
        for t in range(len(C[i])):
            y = rows[1][z]
            j = idx[y]
            if j not in seen:
                w = start + 'a'*t + 'b'
                assert len(w)<=len(rows[0]) and w.count('b')<len(C)
                seen[j] = (w,y)
                todo.append(j)
            z = rows[0][z]
    assert len(seen)==len(C)
    return {j:v[0] for j,v in seen.items()}


def solve(rows, q, exhaustive=False):
    n = len(rows[0])
    C = cycles(rows[0])
    idx = {x:i for i,c in enumerate(C) for x in c}
    r = len(idx)
    d = len(C)-1
    assert q in idx and d>=1
    p = '' if r==n else 'a'*n
    proj = transform(rows,p)
    assert set(proj)==set(idx)
    root = idx[q]
    others = [j for j in range(len(C)) if j!=root]
    if r==n:
        M = {j:len(set(C[j])-{rows[1][x] for x in C[j]}) for j in others}
        chosen = routes(rows,C,idx,q)
    else:
        M = {j:1 for j in others}
        v = paths(rows,q)
        chosen = {j:v[C[j][0]] for j in others}
    assert min(M.values())>=1
    S = sum(M.values())
    assert S<=n
    U = Counter(affine_basis(rows,[int(y==q) for y in proj]))
    for ci in C:
        y = paths(rows,ci[0])
        for cj in C:
            U[y[cj[0]]]+=1
    extra = sum(U.values())
    assert 1<=extra<=(d+1)**2+n+1
    R = extra*n
    load = Counter()
    for i in others:
        u = chosen[i]
        f = compose(transform(rows,u),proj)
        assert idx[f[q]]==i
        U[u]+=R*M[i]
        for j in others:
            misses = len(set(C[j])-{f[x] for x in C[j]})
            if r==n:
                assert misses<=u.count('b')*M[j]
            load[j]+=M[i]*misses
    E = 1+ceil(max(Fraction(load[j],M[j]) for j in others))
    if r==n:
        assert E<=1+d*S
    N = sum(U.values())
    assert N==extra*(1+n*S) and N<=3*n**4
    base = [(u,m,compose(transform(rows,u),proj)) for u,m in U.items()]
    A = [[0 for c in C] for c in C]
    for u,m,f in base:
        assert len(u)<=n
        for x in idx:
            A[idx[x]][idx[f[x]]]+=m
    w = stationarity(A)
    assert max(w)<=(3*n**6)**d
    K = w[root]
    coeff = Counter({0:1})
    for c in C:
        b = Counter()
        for j,m in coeff.items():
            for k in range(len(c)):
                b[j+k] += m
        coeff = b
    shifts = [(j,m,transform(rows,'a'*j)) for j,m in coeff.items()]
    blocks = []
    deficit, touch, incoming = Counter(), Counter(), Counter()
    for u,m,f in base:
        holes = {j:set(C[j])-{f[x] for x in C[j]} for j in others}
        hole = set.union(*holes.values())
        for j,k,g in shifts:
            v = u+p+'a'*j
            h = compose(f,g)
            assert len(v)<=(2 if r==n else 3)*n and set(h)<=set(idx)
            mass = Counter()
            for x in idx:
                mass[h[x]]+=w[idx[x]]
            touch[h[q]]+=m*k
            for y in idx:
                incoming[y]+=mass[y]*m*k
                if idx[y]!=root and mass[y]<w[idx[y]]:
                    assert y in {g[t] for t in hole}
                    deficit[y]+=m*k
            blocks.append((v,m*k,h,mass))
    total = N*sum(coeff.values())
    assert all(incoming[y]==total*w[idx[y]] for y in idx)
    assert all(touch[y]>0 for y in idx)
    assert all(deficit[y]<=E*touch[y] for y in idx if idx[y]!=root)
    smallcases = 0
    def next_step(T):
        nonlocal smallcases
        old = sum(w[idx[y]] for y in T)
        best = None
        less = hit = mean = 0
        for v,m,h,mass in blocks:
            new = sum(mass[y] for y in T)
            mean+=m*new
            less+=m*(new<old)
            hit+=m*(h[q] in T)
            if best is None or (new,len(v))<best[:2]:
                best=(new,len(v),v,h)
        new,_,v,h = best
        assert mean==total*old and new<old
        if old<K:
            assert T and hit>0 and less<=E*hit
            assert less*(old-new)>=hit*(K-old)
            assert E*(K-new)>=(E+1)*(K-old)
            smallcases += 1
        T2 = {x for x in idx if h[x] in T}
        assert sum(w[idx[y]] for y in T2)==new
        return T2,v
    if exhaustive:
        X = [x for x in idx if idx[x]!=root]
        for t in range(1,1<<len(X)):
            T = {x for i,x in enumerate(X) if (t>>i)&1}
            if sum(w[idx[y]] for y in T)<K:
                next_step(T)
    all_tests = smallcases
    T = {q}
    word = ''
    sizes = []
    while T:
        sizes.append(len(T))
        T,v = next_step(T)
        word = v+word
    assert (E+1)**(len(sizes)-1)<=K*E**(len(sizes)-1)
    word = p+word
    assert q not in apply_word(rows,word)
    return dict(n=n,c=d+1,param=E,K=K,weights=w,visits=sizes,word=word,
                support=S,all_tests=all_tests,sample_blocks=len(blocks))


def family(c,m):
    n = c*m
    a = tuple(i//m*m+(i+1)%m for i in range(n))
    b = list(range(n))
    for i in range(c):
        b[i*m] = (i+1)*m if i<c-1 else 1
    rows = (a,tuple(b))
    reset = ('b'*c+'a'*(m-1))*m
    assert apply_word(rows,reset)=={0}
    for x in range(n):
        paths(rows,x)
    return rows


def main():
    rng = Random(1633)
    counts = Counter()
    record = None
    for n in range(3,10):
        for i in range(24):
            a = list(range(n))
            rng.shuffle(a)
            if i%3==0:
                a[rng.randrange(n)] = rng.randrange(n)
            b = tuple(rng.randrange(n) for _ in range(n))
            rows = tuple(a),b
            C = cycles(rows[0])
            if len(C)<2 or not eligible(rows):
                continue
            for q in [c[0] for c in C]:
                result = solve(rows,q,True)
                counts['cases'] += 1
                counts['with_tails'] += len(set(a))<n
                counts['all_low_mass_subsets'] += result['all_tests']
                counts['trajectory_steps'] += len(result['visits'])
                if record is None or len(record['visits'])<len(result['visits']):
                    record = dict(rows=rows,q=q,**result)
    examples=[]
    hard=[]
    for gate,clock,q in [
        ((1,0,3,2,0,5,5), (0,2,1,4,5,6,3), 0),
        ((4,1,5,5,5,0,1,0), (0,2,3,1,5,6,7,4), 0),
        ((5,21,20,15,8,12,7,4,19,20,21,9,14,3,13,9,21,21,21,9,0,17),
         tuple(i//3*3+(i+1)%3 for i in range(21))+(21,), 21)]:
        assert eligible((clock,gate))
        hard.append(dict(clock=clock,gate=gate,q=q,**solve((clock,gate),q,len(clock)<=9)))
    for c,m in [(3,6),(4,5),(5,8),(8,9)]:
        rows = family(c,m)
        result = solve(rows,(c-1)*m+1)
        assert result['support']==c-1 and result['param']<=1+(c-1)**2
        examples.append(result)
    return dict(counts=dict(counts),example=record,families=examples,nontrivial=hard)


if __name__=='__main__':
    assert __debug__
    print(json.dumps(main(),indent=2,sort_keys=True))
