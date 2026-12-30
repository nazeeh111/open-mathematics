"""Exact exposure example in the paper. A certified sector with an unavailable block end."""
from fractions import Fraction as F
from collections import Counter
from itertools import combinations
from realize import det

if not __debug__:
    raise RuntimeError("Do not disable assertions.")


def key(s):
    return "".join(sorted(s))


def cells(s):
    return [key(t) for t in s.split()]


P={"A":(0,0,-3),"B":(0,0,3),"0":(4,0,0),"1":(3,3,0),"2":(0,4,0)}
new=[
    ("x",(2,5,0),"A12 B12"),
    ("y",(1,1,F(-5,2)),"xA1 A01"),
    ("z",(2,-1,-2),"yA0 AB0"),
    ("w",(F(7,4),0,F(7,4)),"zB0 B01"),
    ("t",(1,F(5,4),2),"wB1 xB1"),
    ("u",(F(1,2),2,2),"txB xB2"),
]
axial=cells("AB01 AB12")


def volume(t):
    return det(*(P[i] for i in t))


def hull():
    faces=set()
    for q in combinations(P,3):
        t=key(q)
        sides=[volume(t+i) for i in P if i not in t]
        if min(sides)>=0 or max(sides)<=0:
            assert all(sides)
            faces.add(t)
    assert len(faces)==2*len(P)-4
    return faces


def boundary(mesh):
    C=Counter()
    for t in mesh:
        v=volume(t)
        assert v
        for j in range(4):
            C[t[:j]+t[j+1:],(-1)**j * (1 if v>0 else -1)]+=1
    assert all(n==1 for n in C.values())
    return {f:s for f,s in C if (f,-s) not in C}


def path(seq):
    assert len(seq)==len(set(seq))
    assert all(len(set(t)&set(u))==3 for t,u in zip(seq,seq[1:]))


J=[]
assert set(boundary(axial))==hull()
for name,xyz,targets in new:
    before=hull()
    V=cells(targets)
    old=set(P)
    P[name]=xyz
    visible=set()
    for f in before:
        z=volume(f+name)
        assert z
        if z*volume(f+next(iter(old-set(f))))<0:
            visible.add(f)
    assert visible==set(V)
    step=[key(name+t) for t in V]
    if J:
        J[-1:-1]=step
    else:
        J=step
    assert set(boundary(axial+J))==hull()
path(J)
assert J==cells("xA12 yxA1 yA01 zyA0 zAB0 wzB0 wB01 twB1 txB1 utxB uxB2 xB12")
assert set(cells("A12 B12"))<=set(boundary(J))
assert set("xA1")<=set(J[1]) and set("xB2")<=set(J[-2])
visit=cells("xAB1")+J[1:-1]+cells("xAB2")
path(visit)
before=boundary(J+cells("AB12"))
assert before==boundary(visit)
assert set(cells("AB1 AB2"))<=set(before)
short=cells("A012")+J+cells("B012")
path(short)
assert set(cells("A02 B02"))<=set(boundary(short))
whole=short+cells("AB02")
final=boundary(whole)
assert final==boundary(J+axial)
assert key("AB0") not in final and key("AB2") in final
assert {c for c in whole if set("AB0")<=set(c)}==set(cells("AB02 zAB0"))
print("Two sectors. The pair at AB12 is certified but the whole block hides AB0.")
