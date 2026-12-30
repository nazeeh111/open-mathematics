"""Exact integer realizations for verify.py. No numeric geometry packages."""
from itertools import combinations, product
from collections import Counter
from verify import words, fillings, cycle

def area(p,q,r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])

def det(a,b,c,d):
    return (area(a,b,c)*d[2]-area(a,b,d)*c[2]
            + area(a,c,d)*b[2]-area(b,c,d)*a[2])

def signs(P,H):
    x,y = (0,0,-H), (0,0,H)
    assert all(det(x,y,p,q) for p,q in combinations(P,2))
    assert all(det(x,y,p,q)>0 for p,q in zip(P,P[1:]+P[:1]))
    assert all(det(x,*t)>0>det(y,*t) for t in combinations(P,3))
    S = [det(*t) for t in combinations(P,4)]
    assert all(S)
    return tuple(1 if z>0 else -1 for z in S)

base = [(-2,-2),(-1,-2),(1,0),(0,1),(-1,1),(-2,-1)]


def example():
    points = [p+(z,) for p,z in zip(base,(-1,-1,-1,1,0,0))]
    w = dict(zip(combinations(range(6),4),signs(points,4)))
    meshes = list(fillings(6,w))
    counts = Counter(len(t)-8 for t in meshes)
    assert counts == dict(enumerate((14,21,21,15,9,3)))
    assert not any(cycle(t,6,range(6)) for t in meshes)
    print("integer obstruction",len(meshes),"fillings",sorted(counts.items()))

def realize():
    # Three cyclic shifts and integral lifts with the first three heights zero.
    targets = {tuple(w.values()) for w in words(6)}
    smaller = {tuple(w.values()) for w in words(5)}
    box = range(-20,21)
    for i in range(3):
        plane = base[i:]+base[:i]
        for t in product(range(1,21),box,box):
            P = [p+(z,) for p,z in zip(plane,(0,0,0)+t)]
            L = [det(*q) for q in combinations(P,4)]
            w = tuple((d>0)-(d<0) for d in L)
            if w not in targets:
                continue
            assert signs(P,1000)==w
            targets.remove(w)
            if i==0:
                smaller.discard(signs(P[:5],1000))
    assert not targets and not smaller
    print("integer realizations confirmed for all 74 hexagon and 5 pentagon words")

if __name__ == "__main__":
    example()
    realize()
