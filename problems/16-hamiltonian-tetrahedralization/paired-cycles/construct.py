"""Construct a cheapest prescribed cycle without the pole edge.

Pass exact integer or rational coordinates to solve(). Rim vertices are
numbered 0,...,m-1. A mark i joins the two owner cells over side i,i+1.
A return value of None records that no such cycle exists. Formulae for
the axial special cases are given in the paper.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from nonagon import P, H, J, X, Y
from heptagon import S, T
from realize import det
from verify import A, B, shell

# The single vacancy in each of the following templates is 01.
Q, V = [["0123-","A013 B023 A123 B012 0123"],["0124- 0234-","A014 B034 A234 B023 0234 0124 B012 A124"]]
# U in the article, rotated so the vacancy is 01.
U = ("0124- 0234- 0346+ 3456-",
     "A014 A046 B036 B023 A234 B345 A456 B356 3456 0346 0234 0124 B012 A124")
TABLE = {(4,3): [Q], (5,4): [V], (5,5): [P], (6,6): [H,J],
         (7,6): [U], (7,7): [S,T], (9,9): [X,Y]}


def side(i, j):
    return tuple(sorted((i, j)))


def rotate(seq, mark):
    i = seq.index(mark)
    return seq[i+1:]+seq[:i]


def insert(parent, child, chord):
    """Delete the two copies of the cut mark and join by the two pole faces."""
    u, v = rotate(parent, chord), rotate(child, chord)
    if u[-1][0] != v[0][0]:
        v = v[::-1]
    assert len(set(u[-1]) & set(v[0])) == len(set(u[0]) & set(v[-1])) == 3
    return u+v


def local_cycle(p, rim, marks):
    n = len(rim)
    if n == 3:
        x, y = (A,)+tuple(sorted(rim)), (B,)+tuple(sorted(rim))
        if len(marks)==1:
            return (x, next(iter(marks)), y)
        if len(marks)==2:
            i, j = sorted(marks)
            return (x, i, y, j)
        return None
    for flips, row in TABLE.get((n, len(marks)), ()):
        steps = flips.split()
        for start in range(n):
            for d in (1,-1):
                t = tuple(rim[(start+d*i)%n] for i in range(n))
                if len(marks) != n and side(t[0],t[1]) in marks:
                    continue
                eps = None
                for step in steps:
                    r = det(*(p[t[int(a)]] for a in step[:4]))
                    u = ((r>0)-(r<0))*(1 if step[4]=="+" else -1)
                    if not u or eps is not None and eps!=u:
                        break
                    eps = u
                else:
                    poles = (A,B) if eps==d else (B,A)
                    tr = dict(zip("AB",poles)) | {str(i):v for i,v in enumerate(t)}
                    order = [tuple(sorted(tr[a] for a in z)) for z in row.split()]
                    walk = []
                    seen = set()
                    for c, e in zip(order,order[1:]+order[:1]):
                        walk.append(c)
                        shared = tuple(sorted(set(c)&set(e)))
                        if len(shared)==2 and shared in marks:
                            assert {c[0],e[0]}=={A,B}
                            walk.append(shared)
                            seen.add(shared)
                        else:
                            assert len(shared)==3
                    assert marks==seen
                    return tuple(walk)
    return None


def check_cycle(p, n, marks, walk):
    assert len(walk)==len(set(walk))>=3
    assert marks=={v for v in walk if len(v)==2}
    shell_sign = shell(n)
    incidence = Counter()
    for i,c in enumerate(walk):
        left, right = walk[i-1], walk[(i+1)%len(walk)]
        if len(c)==2:
            assert len(left)==len(right)==4
            assert {left[0],right[0]}=={A,B}
            assert set(c)<=set(left)&set(right)
            continue
        assert len(set(c))==len(c)==4 and not {A,B}<=set(c)
        if len(right)==4:
            assert len(set(c)&set(right))==3
        z = det(*(p[j] for j in c))
        assert z!=0
        for j in range(4):
            f=c[:j]+c[j+1:]
            incidence[f, (-1)**j*((z>0)-(z<0))]+=1
    assert all(incidence[f,s]==1 for f,s in shell_sign.items())
    for (f,s),mult in incidence.items():
        assert mult==1
        if f in shell_sign:
            assert s==shell_sign[f]
        else:
            assert incidence[f,-s]==1
    assert sum(1 for c in walk if len(c)==4 and c[0]<0)==2*n-4


def solve(a, b, vertices, marked):
    """Return (number of rim tetrahedra, cycle) or None.

    Each entry of the cycle is a sorted cell or a marked pair of rim
    indices. The poles are -2 and -1. Orient input with [Aijk]>0>[Bijk].
    The reference implementation favors simple checks over speed.
    """
    v = tuple(vertices)
    n = len(v)
    assert n>=3
    p = dict(enumerate(v)) | {A:a, B:b}
    for i,j,k in combinations(range(n),3):
        assert det(a,v[i],v[j],v[k])>0>det(b,v[i],v[j],v[k])
    assert all(det(a,b,v[i],v[(i+1)%n])>0 for i in range(n))
    rim = {side(i,(i+1)%n) for i in range(n)}
    marked = set(marked)
    assert marked<=set(range(n))
    marks = {side(i,(i+1)%n) for i in marked}
    assert marks<=rim

    order = intervals(p,tuple(range(n)),marks)
    if order is None:
        return None
    check_cycle(p,n,marks,order)
    cost = sum(1 for c in order if len(c)==4 and c[0]>=0)
    return cost,order

def intervals(p, sites, marks):
    """The small dissection search, also valid for a consecutive subproblem."""
    n=len(sites)
    rim={side(sites[j],sites[(j+1)%n]) for j in range(n)}
    @lru_cache(None)
    def polygon(i,j):
        target = None
        for width in (3,4,5,6,7,9):
            if width>j-i+1:
                break
            for mid in combinations(range(i+1,j),width-2):
                face = tuple(sites[t] for t in (i,)+mid+(j,))
                edges = {side(x,y) for x,y in zip(face,face[1:]+face[:1])}
                seq = local_cycle(p,face,(edges-rim)|(edges&marks))
                if seq is None:
                    continue
                indices = (i,)+mid+(j,)
                for x,y in zip(indices, indices[1:]):
                    if y==x+1:
                        continue
                    part = polygon(x,y)
                    if part is None:
                        break
                    seq = insert(seq,part,side(sites[x],sites[y]))
                else:
                    if target is None or len(seq)<len(target):
                        target = seq
        return target
    return polygon(0,n-1)
