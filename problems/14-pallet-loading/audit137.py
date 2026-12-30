"""Exact audit of the seed, its residual cells and the row relaxation."""
from collections import Counter
from fractions import Fraction
from itertools import product

import exact137 as ex


def direct():
    runs,marks=ex.seed()
    counts=Counter()
    for x,y,w,h,k,c in runs:
        for t in range(k):
            for i,j in product(range(w),range(h)):
                counts[x+t*w+i,y+j]+=c
    deficit=Counter({(x,y):7-counts[x,y] for x,y in product(range(137),range(30))})
    expected=Counter()
    for y,Y,x,X,v in [(0,6,108,108,1),(0,6,135,136,5),(9,13,54,55,1),
                      (9,13,109,109,1),(14,15,91,91,1),(16,20,54,55,4),
                      (16,20,81,81,2),(16,20,109,109,2),(21,22,77,80,1),
                      (21,22,92,94,1)]:
        for cell in product(range(x,X+1),range(y,Y+1)):
            expected[cell]=v
    ex.require(+deficit==expected and not -deficit and sum(deficit.values())==168)
    ex.require(all(deficit[point]==0 for point in marks))
    ex.require(all(0<=x<137 and 0<=y<30 for x,y in counts))
    ex.require(len(set(marks))==len(marks)==454)
    ex.require(set(marks)=={(136-x,29-y) for x,y in marks})
    marked=set(marks)
    for w,h in [(9,7),(7,9)]:
        totals=Counter()
        for x,y in product(range(138-w),range(31-h)):
            z=sum((i,j) in marked for i,j in product(range(x,x+w),range(y,y+h)))
            totals[z]+=1
        ex.require(min(totals)==7)
        print("Mark counts",w,h,dict(sorted(totals.items())))


def row_relaxation():
    # Aggregated horizontal and vertical starts, each in 1/28 units.
    X={0:252,7:252,9:168,14:171,16:168,23:252}
    Y={0:224,14:108,21:224}
    ex.require(sum(X.values())+sum(Y.values())==1819)
    def row(y):
        return tuple(sum(v for j,v in weights.items() if j<=y<j+h)
                     for weights,h in ((X,7),(Y,9)))
    # Ordinary row profile coefficients in units of 1/56.
    def mixture(y):
        if y<9 or y>=23:
            return {(9,8):56}
        if y<14:
            return {(15,0):56}
        if y<21:
            return {(15,0):29,(9,8):27}
        return {(2,17):24,(9,8):32}
    for j in range(30):
        M=mixture(j)
        ex.require(sum(M.values())==56 and min(M.values())>0)
        ex.require(all(9*x+7*y<=137 for x,y in M))
        ex.require(tuple(sum(q[i]*z for q,z in M.items()) for i in range(2))
                   ==tuple(2*t for t in row(j)))
    # Dual in units of 1/336.
    r={6:84,8:27,13:57,15:27,17:28,20:29,22:27,24:28,26:28,27:1,29:27}
    rows=[(4*r.get(y,0),3*r.get(y,0)+3*(y in (8,22))) for y in range(30)]
    for i,h in enumerate((7,9)):
        ex.require(min(sum(row[i] for row in rows[j:j+h]) for j in range(31-h))==336)
    M=ex.patterns(137,9,7)
    raw=sum(max(u*x+v*y for x,y in M) for u,v in rows)
    ex.require(Fraction(raw,336)==Fraction(1819,28))
    print("Exact row relaxation", Fraction(raw,336))


def rejects():
    for bad in (False,1,0,-7,2.0,None,'10'):
        try:
            ex.certificate(bad)
        except ValueError:
            pass
        else:
            raise ValueError("Accepted an invalid parameter.")
    runs,marks=ex.seed()
    for bad_runs,bad_marks in [(runs[:-1],marks),(runs,marks[:-1]),
                               (runs,[(0,0)]*454),
                               ([(0,0,9,7,1,7)]*64+[(0,0,9,7,1,6)],marks),
                               ([(0.0,*runs[0][1:])]+runs[1:],marks)]:
        try:
            ex.check(ex.dimensions(2),bad_runs,bad_marks)
        except ValueError:
            pass
        else:
            raise ValueError("Accepted corrupted data.")
    print("Rejected 7 invalid parameters and 5 corrupted certificates")


if __name__=="__main__":
    direct()
    row_relaxation()
    rejects()
