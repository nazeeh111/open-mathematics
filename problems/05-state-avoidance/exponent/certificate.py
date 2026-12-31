#!/usr/bin/env python3
"""Construct witnesses using only transition rows. All counts are integers."""
import gzip
import hashlib
import json
from collections import Counter, deque
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent


def compose(f, g):
    return tuple(g[x] for x in f)


def transform(rows, word):
    f = tuple(range(len(rows[0])))
    for c in word:
        f = compose(f, rows['ab'.index(c)])
    return f


def apply_word(rows, word):
    # Independent of the block transformations used to design the word.
    live = set(range(len(rows[0])))
    for a in word:
        row = rows['ab'.index(a)]
        live = {row[x] for x in live}
    return live


def shortest(rows, start, end, step):
    seen = {start: ''}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        if end(x):
            return seen[x]
        for c,row in zip('ab', rows):
            y = step(x, row)
            if y not in seen:
                seen[y] = seen[x]+c
                queue.append(y)
    return None


def eligible(rows):
    n = len(rows[0])
    assert len(rows) == 2 and all(len(row) == n for row in rows)
    assert all(0 <= x < n for row in rows for x in row)
    for start in range(n):
        reach = {start}
        for _ in range(n):
            reach.update(y for y in [row[x] for x in reach for row in rows])
        if len(reach) != n:
            return False
    full = frozenset(range(n))
    return shortest(rows, full, lambda x: len(x)==1,
                    lambda x, row: frozenset(row[y] for y in x)) is not None


def independent(row, basis):
    for j, b in sorted(basis.items()):
        if row[j]:
            row = [b[j]*x-row[j]*y for x,y in zip(row,b)]
            d = gcd(*row)
            if d > 1:
                row = [x//d for x in row]
    for j, x in enumerate(row):
        if x:
            basis[j] = row
            return True
    return False


def discrepancy(rows, P, D, q, proj, b):
    n = len(proj)
    # The extra coordinate represents the constant term.
    queue = deque([('', [b*int(x in P)+int(x in D) for x in range(n)] + [1])])
    basis = {}
    while queue:
        w,v = queue.popleft()
        assert len(w) <= n
        if sum(v[x] for x in range(n) if proj[x] == q) != b:
            return w
        if independent(v[:], basis):
            for c,row in zip('ab', rows):
                y = [0]*n + [1]
                for x,i in enumerate(row):
                    y[i] += v[x]
                queue.append((w+c,y))
    raise AssertionError("All tested weighted observations agree")


def two_cycles(rows, q, clock):
    n = len(rows[0])
    c = 'ab'[clock]
    p = c*n
    proj = transform(rows, p)
    D = set(proj)
    if q not in D:
        assert q not in apply_word(rows, p)
        return p, 'tail'
    P = {q}
    for _ in range(n):
        P.update([rows[clock][i] for i in P])
    D -= P
    assert D and P
    G = [(c*i,transform(rows,c*i)) for i in range(len(D))]
    assert all({g[x] for _,g in G} == D for x in D)
    assert all({g[x] for x in P} == P for _,g in G)
    choose = {}
    for i in range(len(P)):
        z = c*i
        f = transform(rows,z)
        for y in P:
            if f[y] == q:
                assert {x for x in P|D if f[x] == q} == {y}
                choose[y] = z
    assert set(choose) == P

    def gate(u):
        assert len(u) <= n
        f = compose(transform(rows,u),proj)
        incoming = Counter(f[x] for x in D)
        empty = P-{f[x] for x in P}
        e = sum(f[x] in D for x in P)
        h = sum(incoming[y] for y in P)
        assert len(empty) >= e
        candidate = min(((incoming[y], y) for y in empty), default=None)
        return u+p,f,e,h,candidate

    u = shortest(rows,q,lambda x:proj[x] in D, lambda x,row:row[x])
    regular = gate(u)
    _, _, e, h, (b, y) = regular
    assert 0 < e and e*b <= h
    if not b:
        answer = p + regular[0] + choose[y]
        assert q not in apply_word(rows,answer)
        return answer,'seed'
    initial = regular
    extra = regular
    why = 'strict'
    if b*e == h:
        other = gate(discrepancy(rows,P,D,q,proj,b))
        _, _, t, d, candidate = other
        if b*t < d:
            extra = other
            why = 'different-gate'
        else:
            assert candidate and candidate[0] < b
            initial = other
            why = 'smaller-seed'
    k, y = initial[4]
    v = initial[0]+choose[y]
    T = {x for x in P|D if transform(rows,v)[x] == q}
    assert T <= D and len(T)==k
    steps = 0
    while T:
        k = len(T)
        base, f, out, inc, _ = extra if k == b else regular
        assert inc > out*k
        targets = [({x for x in P|D if g[f[x]] in T},r) for r,g in G]
        assert sum(len(Y & D)+k*len(Y & P) for Y,_ in targets) == k*(len(D)-inc+k*out)
        S, r = min(targets,key=lambda pair:(len(pair[0]&D)+k*len(pair[0]&P),len(pair[1])))
        assert S <= D and len(S) < k
        assert len(D)*(k-len(S)) >= k*max(inc-out*k,b-k)
        v = base+r+v
        T = S
        steps += 1
    word = p+v
    s = isqrt(len(D)-1)+1
    assert steps <= 1+6*s and len(word) <= (7+18*s)*n
    assert q not in apply_word(rows,word)
    return word,why


def cycle_count(row):
    unseen = set(range(len(row)))
    num = 0
    while unseen:
        start = min(unseen)
        path = set()
        while start in unseen:
            unseen.remove(start)
            path.add(start)
            start = row[start]
        num += start in path
    return num


def sample():
    stats = Counter()
    examples = {}
    def test(rows):
        clocks = [i for i,r in enumerate(rows) if cycle_count(r)==2]
        if not clocks or not eligible(rows):
            return
        stats['tables'] += 1
        n = len(rows[0])
        for i in clocks:
            for q in range(n):
                w, why = two_cycles(rows,q,i)
                stats[why] += 1
                if why not in examples:
                    full = frozenset(range(n))
                    opt = shortest(rows,full,lambda X:q not in X,
                          lambda X,a:frozenset(a[x] for x in X))
                    assert len(opt)<=len(w)
                    examples[why] = dict(rows=rows,target=q,clock=i,word=w,optimum=opt)
    for n in range(2,5):
        for rows in combinations_with_replacement(product(range(n),repeat=n),2):
            test(rows)
    rng = Random(20261229)
    for n in range(5,13):
        for _ in range(60):
            cut = rng.randrange(1,n)
            clock = tuple(range(1,cut))+(0,)+tuple(range(cut+1,n))+(cut,)
            test((tuple(rng.randrange(n) for _ in range(n)),clock))
    return dict(counts=dict(stats), examples=examples)


def historical():
    path = HERE.parent/'resolution'/'dfa.json.gz'
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == '8756226cb77871dbf07977019c9684fc9c1bd788d727b5695592b3fb285f52ad'
    data = json.loads(gzip.decompress(raw))
    a, b = data['a'],data['b']
    n = len(a)
    q, guard, m, tau = 0,10241,512,9216
    P, D = {q,guard},set(range(1,m+1))
    assert n == 20481 and set(a) == P|D
    assert all(a[a[x]]==x for x in P|D)
    assert {x for x in P|D if a[x]==q} == {guard}
    assert {x for x in P|D if x==q} == {q}
    # Compute the blocks on named states directly, with repeated squaring
    # used only to evaluate long runs of the clock.
    powers = [b]
    while 1 << len(powers) <= tau:
        powers.append(compose(powers[-1],powers[-1]))
    def block(i,x):
        for j,f in enumerate(powers):
            if (i>>j)&1:
                x=f[x]
        return a[x]
    rotations = [{x:block(i,x) for x in P|D} for i in range(m)]
    assert all({r[x] for r in rotations}==D for x in D)
    assert all({r[x] for x in P}==P for r in rotations)
    regular = {x:block(tau,x) for x in P|D}
    extra = {x:block(tau+1,x) for x in P|D}
    T = {x for x in P|D if regular[x]==q}
    threshold = len(T)
    assert threshold == 256 and T <= D
    assert sum(regular[x] in D for x in P)==1
    assert sum(regular[x] in P for x in D)==threshold
    assert all(extra[x] in P for x in P)
    assert sum(extra[x] in P for x in D)>0
    runs = [tau]
    sizes = [threshold]
    while T:
        k = len(T)
        use = extra if k == threshold else regular
        def rank(i):
            r = rotations[i]
            return sum((k if x in P else 1) for x in P|D if r[use[x]] in T)
        t = min(range(m),key=rank)
        r = rotations[t]
        T = {x for x in P|D if r[use[x]] in T}
        assert T <= D and len(T)<k and m*(k-len(T))>=k*(threshold-k)
        sizes.append(len(T))
        runs[:0] = [tau+(use is extra),t]
    runs.insert(0,0)
    w = ''.join('b'*i+'a' for i in runs)
    image = apply_word((a,b),w)
    assert q not in image
    return dict(order=n,runs=runs,sizes=sizes,length=len(w),image=sorted(image))


if __name__ == '__main__':
    assert __debug__
    print(json.dumps(dict(historical=historical(),two_cycles=sample()),indent=2,sort_keys=True))
