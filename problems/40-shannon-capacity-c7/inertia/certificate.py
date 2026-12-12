"""Exact arithmetic for the degree-ten moment identities in the paper.

A triple (a,b,c) represents a+b*r+c*r^2, where r=2*cos(2*pi/7).
The only imports are from the standard library.
"""
from functools import cache
from itertools import permutations
import json
import sys
from math import gcd, prod
from pathlib import Path

D = 10
SIZE = (D+1)*(D+2)//2
O, I, X = (0,0,0), (1,0,0), (0,1,0)


def check(value, message):
    if not value:
        raise ValueError(message)


def mul(a,b):
    x,y,z = a
    u,v,w = b
    g,h = y*w+z*v, z*w
    return x*u+g-h, x*v+y*u+2*g-h, x*w+y*v+z*u-g+3*h


def add(a,b):
    return a[0]+b[0], a[1]+b[1], a[2]+b[2]


def sub(a,b):
    return a[0]-b[0], a[1]-b[1], a[2]-b[2]


def scale(a,s):
    return a[0]*s, a[1]*s, a[2]*s


def sign(a):
    if a == O:
        return 0
    # The cubic is increasing on [1,2] and has a single root there.
    lo,hi,m = 1,2,1
    u,v,w = a
    while True:
        lower = u*m*m + v*(lo if v>0 else hi)*m + w*(lo if w>0 else hi)**2
        upper = u*m*m + v*(hi if v>0 else lo)*m + w*(hi if w>0 else lo)**2
        if lower>0:
            return 1
        if upper<0:
            return -1
        z = lo+hi
        lo,hi,m = 2*lo,2*hi,2*m
        if z**3+z*z*m-2*z*m*m-m**3 > 0:
            hi = z
        else:
            lo = z


def reciprocal(a):
    x,y,z = a
    _,b,c = mul(a,X)
    _,e,f = mul(a,(0,0,1))
    adj = b*f-c*e, z*e-y*f, y*c-z*b
    det,z1,z2 = mul(a,adj)
    check(det and not (z1 or z2), "singular factor")
    return adj,det


def divide(a,inv):
    adj,d = inv
    x,y,z = mul(a,adj)
    check(x%d==0 and y%d==0 and z%d==0, "inexact division")
    return x//d, y//d, z//d


def recurrence(x,y):
    u = [x,y]
    for _ in range(5):
        u.append(sub(mul(X,u[-1]),u[-2]))
    return u


REAL = recurrence((2,0,0),X)
IMAG = recurrence(O,I)


@cache
def column(t):
    # Coefficients of the product of ten linear forms in two variables.
    p = {(0,0):I}
    for k,count in enumerate(t):
        for _ in range(count):
            q = dict(p)
            for (i,j),v in p.items():
                q[i+1,j] = add(q.get((i+1,j),O),mul(v,REAL[k]))
                q[i,j+1] = add(q.get((i,j+1),O),mul(v,IMAG[k]))
            p = q
    return tuple(p[n-j,j] for n in range(D+1) for j in range(n+1))


def solve(types):
    # Fraction-free elimination over the ring of integral triples.
    a = [list(row)+[I if i==0 else O]
         for i,row in enumerate(zip(*(column(t) for t in types)))]
    n = SIZE
    check(len(a)==n and len(types)==n, "basis size")
    last = I
    for k in range(n-1):
        j = next(i for i in range(k,n) if a[i][k]!=O)
        a[k],a[j] = a[j],a[k]
        row = a[k]
        pivot,inv = row[k],reciprocal(last)
        for i in range(k+1,n):
            part = a[i]
            low = part[k]
            for l in range(k+1,n+1):
                u = sub(mul(pivot,part[l]),mul(low,row[l]))
                part[l] = divide(u,inv)
            part[k] = O
        last = pivot
    det = a[-1][-2]
    weights = [O]*n
    for k in reversed(range(n)):
        t = mul(a[k][-1],det)
        for j in range(k+1,n):
            t = sub(t,mul(a[k][j],weights[j]))
        weights[k] = divide(t,reciprocal(a[k][k]))
    # Write the coefficients over a single positive rational denominator.
    inv,den = reciprocal(det)
    weights = [mul(v,inv) for v in weights]
    common = gcd(den,*(a for w in weights for a in w))
    common *= 1 if den>0 else -1
    return den//common, [tuple(u//common for u in w) for w in weights]


def verify_identity(types,den,weights):
    check(den>0 and len(weights)==len(types)>0, "denominator or number of weights")
    check(all(sign(w)>0 for w in weights), "nonpositive weight")
    p = [O]*SIZE
    for t,w in zip(types,weights,strict=True):
        for i,c in enumerate(column(t)):
            p[i] = add(p[i],mul(w,c))
    check(p==[(den,0,0)]+[O]*(SIZE-1), "moment identity")


@cache
def cheap(t):
    blocks = []
    for k in t:
        blocks.append((k,1))
        while len(blocks)>1:
            a,b = blocks[-2]
            c,d = blocks[-1]
            if a*d>=b*c:
                break
            blocks[-2:] = [(a+c,b+d)]
    return prod((5*k)**k for k,l in blocks)<=prod((D*l)**k for k,l in blocks)


def directions():
    return {(0,*a) for a in permutations(range(1,7)) if a[0]<=3}


def rep(v):
    z = 1 if (v[1]-v[0])%7<=3 else -1
    return tuple(z*(x-v[0])%7 for x in v)


def triangle(v):
    a,b,c = sorted(v[-3:])
    return max(b-a,c-b,a+7-c)<=3


def coverage(types,missing):
    still = set()
    orders = [tuple((sign*x+r)%7 for x in range(7)) for r in range(7) for sign in (1,-1)]
    for p in missing:
        for m in orders:
            order = tuple(m[x] for x in p)
            if all(cheap(tuple(row[x] for x in order)) for row in types):
                break
        else:
            still.add(p)
    return still


def all_types(d=D, q=7):
    if q==1:
        yield (d,)
        return
    for a in range(d+1):
        for u in all_types(d-a,q-1):
            yield (a,)+u


def read_table(path):
    records = []
    for line in path.read_text().splitlines():
        if line.startswith("  "):
            tag = line[:6].strip()
            if tag:
                check(int(tag)==len(records)+1, "rule number")
                records.append([])
            records[-1].extend(int(i) for i in line[6:].split())
    check(len(records)==9, "number of rules")
    words = list(all_types())
    check(len(words)==8008, "composition count")
    for s in records:
        check(len(s)==len(set(s))==SIZE and min(s)>=0 and max(s)<8008, "list of types")
    return [[words[i] for i in s] for s in records]


def main():
    root = Path(__file__).resolve().parent
    types_file = root/'types.tex'
    if not types_file.is_file():
        types_file = root.parent/'types.tex'
    rules = read_table(types_file)
    full = sys.argv[1:]==['--solve']
    check(full or not sys.argv[1:], "usage: python3 -B certificate.py [--solve]")
    weights = [] if full else json.loads((root/'weights.json').read_text())
    check(full or len(weights)==9, "number of lists of weights")
    initial = directions()
    check(initial=={rep(p) for p in permutations(range(7))}, "representatives")
    missing = {v for v in initial if not triangle(v)}
    print(len(initial), "directions,", len(initial)-len(missing), "by triangles")
    for i,types in enumerate(rules,1):
        if full:
            d,values = solve(types)
        else:
            d,values = weights[i-1]
            check(type(d) is int and all(len(w)==3 and all(type(x) is int for x in w)
                                         for w in values), "weight format")
            values = list(map(tuple,values))
        verify_identity(types,d,values)
        before = len(missing)
        missing = coverage(types,missing)
        print("Rule",i,"verified.",before-len(missing),"new directions,",len(missing),
              "left.",flush=True)
    check(not missing, "uncovered order")
    print("PASS. All degree-ten identities, positive weights and all 5040 orders.")


if __name__=='__main__':
    main()
