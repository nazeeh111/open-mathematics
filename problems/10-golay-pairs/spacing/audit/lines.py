"""Check every signed factor using the regular representation of the quotient ring.
No root or slope indexing and no dependency on cover.py. Input factors.txt is text.
"""
from itertools import product
from collections import Counter

def rotations(v,s):
    for _ in range(4):
        yield v
        v = (s*v[3],*v[:3],s*v[7],*v[4:7])

def basis(v,s):
    a = [list(x) for x in rotations(v,s)]
    p = 0
    for i in range(8):
        k = next((k for k in range(p,4) if a[k][i]%5), None)
        if k is None: continue
        a[p],a[k] = a[k],a[p]
        c = pow(a[p][i],-1,5)
        a[p] = [x*c%5 for x in a[p]]
        for k in range(4):
            if k==p: continue
            c = a[k][i]
            a[k] = [(x-c*y)%5 for x,y in zip(a[k],a[p])]
        p += 1
    return tuple(tuple(b) for b in a[:p])

def contains(b,v):
    for w in b:
        k = next(i for i,x in enumerate(w) if x)
        v = [(x-v[k]*y)%5 for x,y in zip(v,w)]
    return all(x%5==0 for x in v)

def parity(v):
    return tuple(sum((x%2)<<i for i,x in enumerate(v[j:j+4])) for j in (0,4))

recorded = [tuple(map(int,l.split())) for l in open('factors.txt')]
assert len(recorded)==50
for s in [1,-1]:
    lines = set()
    exact = []
    for v in product(range(-2,3),repeat=8):
        E = sum(x*x for x in v)
        if E%5: continue
        norm = tuple(sum(x*y for x,y in zip(v,r)) for r in rotations(v,s))
        if any(c%5 for c in norm): continue
        if norm==(5,0,0,0): exact.append(v)
        b = basis(v,s)
        if len(b)==4: lines.add(b)
    print('sign',s,'primitive lines',len(lines),'integral norm five',len(exact))
    assert len(lines)==(24 if s==1 else 26)
    selected = [x for x in recorded if x[0]==s]
    assert sorted(x[3] for x in selected)==list(range(len(lines)))
    used = set()
    for _,a,b,k,*v in selected:
        assert tuple(v) in exact and (a,b)==parity(v)
        used.update(y for y in lines if contains(y,v))
    assert used==lines
    leftovers = lines.copy()
    for pat in [(0,1),(1,15),(5,7),(5,11)]:
        table = [v for v in exact if parity(v)==pat]
        new = {b for b in leftovers if any(contains(b,v) for v in table)}
        leftovers -= new
        print('pattern',pat,'new',len(new),'recorded',sum(x[1:3]==pat for x in selected))
        assert len(new)==sum(x[1:3]==pat for x in selected)
    assert not leftovers
print('OK')
