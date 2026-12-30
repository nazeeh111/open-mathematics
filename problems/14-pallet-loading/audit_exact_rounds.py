"""Independent and expanded tests for exact_rounds.py (Python 3.10+)."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd

import exact_rounds as paper


counts = Counter()


def check(ok, *context):
    if not ok:
        raise ValueError(*context or ("failed strip check",))


def map_table(v, w, length):
    """Direct dynamic program for the change of both tile sizes."""
    a, b = 3*v+1, 4*v+1
    A, B = (3*w+1, 4*w+1) if w is not None else (3, 4)
    table = [0]
    for i in range(1, length+1):
        table.append(max(table[-1],
                         table[i-a]+A if i >= a else 0,
                         table[i-b]+B if i >= b else 0))
    for i, y in enumerate(table):
        check(y == paper._coordinate(i, v, w), v, w, i, y)
    counts['prefix comparisons'] += len(table)
    return table


def rows(d, ell):
    a, b, t = 3*d+1, 4*d+1, 2*d+ell
    W, H = 3*t*b+d, 3*a+b
    h, v = 3*(t-d), Fraction(3*ell*b, a)
    horizontal = {0:h, a:h, b:3*d, 2*a:h-3*v/4, a+b:3*d, 2*a+b:h}
    vertical = {0:4*d, 2*a:v, 3*a:4*d}
    target = 13*t - Fraction(ell, 4*a)
    check(sum(horizontal.values()) + sum(vertical.values()) == target)
    P, Q, R = (h,4*d), (3*t,0), (h-a,4*d+b)
    check(min(R) >= 0 and max(x*b+y*a for x,y in (P,Q,R)) == W)
    def mix(A, B, r):
        check(0 <= r <= 1)
        return tuple((1-r)*x+r*y for x,y in zip(A,B))
    pairs = {P, Q, mix(Q,P,v/(4*d)), mix(P,R,Fraction(3*ell, a))}
    for k in range(H):
        left = sum(w for i,w in horizontal.items() if i <= k < i+a)
        right = sum(w for i,w in vertical.items() if i <= k < i+b)
        check((left,right) in pairs)
    # Independent row prices, represented in units of 1/(32a).
    z = 8*b
    horizontal, vertical = [0]*H, [0]*H
    for y,x,p in ((a-1,32*a,24*a),(b-1,z,8*a),
                  (2*a-1,32*a-z,24*a-6*b),(2*a,4*b,3*b)):
        for i in (y,H-1-y):
            horizontal[i] += x
            vertical[i] += p
    for vector, height in ((horizontal,a),(vertical,b)):
        check(min(sum(vector[y:y+height]) for y in range(H+1-height)) == 32*a)
    price = sum(max(x*i + y*((W-b*i)//a) for i in range(W//b+1))
                for x,y in zip(horizontal,vertical))
    check(price == 32*a*target)
    counts['row checks'] += H


def strips(d, ell):
    """Literal width strings. 0 denotes width a and 1 width b."""
    a, b, t = 3*d+1, 4*d+1, 2*d+ell
    W = 3*t*b+d
    starts = ((0,3*a),(0,a,a+b,2*a+b))
    first, last = "111", "0000"
    words = [first*(d+ell)+last*d]
    words += [last*d+first*(d+ell)]*(a-3*ell)
    for j in range(d):
        part = "".join(first if (i-j)%d < ell else last for i in range(d))
        words += [first*d+last*ell+part]*3
    for j in range(3*ell):
        words.append(last*d+"1"*j+"0"+"1"*(3*ell-1-j)+last*d)
    check(len(words) == 2*a)
    T, J = [0]*W, [0]*W
    tiles = []
    for word in words:
        x = 0
        for digit in word:
            w, h = (a,b) if digit == "0" else (b,a)
            for y in starts[int(digit)]:
                tiles.append((x,y,w,h))
            if w == b:
                for k in range(x,x+w):
                    T[k] += 1
            x += w
        check(x == W)
    for j in range(a):
        gap = (3*d+j+1)*b if j < 3*ell-1 else 3*t*b
        for k in range(0,3*t*b,b):
            x = k+d if k >= gap else k
            for y in (b,2*a):
                tiles.append((x,y,b,a))
            for i in range(x,x+b):
                J[i] += 1
    for x in range(W):
        special = 3*d < x//b < 3*(d+ell) and x%b < d
        check(T[x] == a+1 if special else T[x] <= a)
        check(J[x] == a-1 if special else J[x] <= a)
        check(T[x]+J[x] <= 2*a)
    counts['strip columns'] += W
    counts['literal strips'] += len(words) + a
    return tiles


def dual(d, ell, u, p):
    """Check all canonical integral placements against explicit prices."""
    a, b, t = 3*u+1, 4*u+1, 2*d+ell
    W, H = 3*t*b+d, 3*a+b
    cols = [p._columns(x) for x in range(W+1)]
    rows = [p._rows(y) for y in range(H+1)]
    units = 2*(3*d+1)**2
    check(cols[-1] == (3*t*(3*d+1), (3*t+1)*d))
    check(rows[-1] == (2*(4*(3*d+1)-d), 4*(3*d+1)))
    for chain in (cols,rows):
        check(all(i <= j and k <= l
                  for (i,k),(j,l) in zip(chain,chain[1:])))
    scores = map_table(u, None, W)
    for w,h in ((a,b),(b,a)):
        lower = min(scores[x+w]-scores[x] for x in range(W-w+1))
        upper = min(scores[y+h]-scores[y] for y in range(H-h+1))
        check(lower*upper == 12)
        X = [(c-a0,e-b0) for (a0,b0),(c,e) in zip(cols,cols[w:])]
        Y = [(c-a0,e-b0) for (a0,b0),(c,e) in zip(rows,rows[h:])]
        check(min(x*p0+y*q for (x,y),(p0,q) in product(X,Y)) == units)
        counts['literal placement prices'] += len(X)*len(Y)
    counts['canonical boards'] += 1


def original(d, ell, u, g, transpose, flip, extra, tiles):
    t, a, b = 2*d+ell, 3*u+1, 4*u+1
    w, h = (3*t*b+d)*g, (3*a+b)*g
    if extra:
        w, h = w+g-1, h+u*g-1
    A,B = (h,w) if transpose else (w,h)
    x,y = (b*g,a*g) if flip else (a*g,b*g)
    args = A,B,x,y
    N = 13*t
    p = paper.recognize(*args,N)
    check(p is not None and paper.verify(*args,N,p))
    check(paper.decide(*args,N-1) is True and paper.decide(*args,N) is False)
    bits = paper.encode(*args,N,p)
    check(len(bits) == 3*max(*args,N).bit_length())
    check(paper.read(*args,N,bits) == p)
    for bad in (bits[1:], bits+"1", None, "x"+bits[1:],
                str(1-int(bits[0]))+bits[1:]):
        check(paper.read(*args,N,bad) is None)
        counts['malformed bit strings'] += 1
    check(paper.verify(*args,N,p._replace(d=d+1)) is False)
    check(paper.verify(*args,N,tuple.__new__(paper.Plan,())) is False)
    check(paper.verify(*args,N,p._replace(transpose=int(transpose))) is False)
    counts['original boards'] += 1
    counts['max input field bits'] = max(counts['max input field bits'],
                                         max(*args,N).bit_length())
    counts['max occurrence count bits'] = max(counts['max occurrence count bits'],
                                              p.occurrences.bit_length())

    def physical(tile):
        X,Y,U,V = tile
        check(0 <= X <= A-U and 0 <= Y <= B-V and (U,V) in ((x,y),(y,x)))
        check(p.price(X,Y,X+U,Y+V) >= 1)
        check(p.price(X,Y,X+U,Y+V,single=True) >= 1)
        return tile

    if tiles is None:
        for i in (0,N//2,N-2):
            physical(p.whole(i))
        a0 = 3*d+1
        ordinary = (2*a0-3*ell)*(12*(d+ell)+8*d)
        special = 3*ell*(4*(3*ell-1)+2*(8*d+1))
        for i in (0, p.occurrences-1, ordinary-1, ordinary, ordinary+special-1,
                  ordinary+special, p.occurrences//2, p.occurrences//3):
            X,Y,U,V = physical(p.occurrence(i))
            check(p.price(X,Y,X+U,Y+V) == 1)
            counts['large occurrence lookups'] += 1
        return
    check(len(tiles) == p.occurrences)
    for i,tile in enumerate(tiles):
        X,Y,U,V = tile
        expected = (Y,X,V,U) if transpose else tile
        check(p.occurrence(i) == tuple(g*v for v in expected))
        counts['occurrences matched'] += 1
    whole = [physical(p.whole(i)) for i in range(N-1)]
    for (i,j,c,e),(l,k,f,h0) in combinations(whole,2):
        check(i+c <= l or l+f <= i or j+e <= k or k+h0 <= j)
    counts['whole tiles'] += len(whole)
    if g == 1 and not transpose and not extra:
        dual(d,ell,u,p)
        # Raw physical cell loads by the four corners of each occurrence.
        events = [[0]*(B+1) for _ in range(A+1)]
        for X,Y,U,V in tiles:
            check(p.price(X,Y,X+U,Y+V) == 1)
            events[X][Y] += 1
            events[X+U][Y] -= 1
            events[X][Y+V] -= 1
            events[X+U][Y+V] += 1
        for i in range(A):
            for j in range(B):
                if i:
                    events[i][j] += events[i-1][j]
                if j:
                    events[i][j] += events[i][j-1]
                if i and j:
                    events[i][j] -= events[i-1][j-1]
                check(0 <= events[i][j] <= p.denominator)
        counts['cell loads'] += A*B


def run():
    for d in range(1,10):
        for ell in range(1,d+1):
            seed = strips(d,ell)
            rows(d,ell)
            t, b0 = 2*d+ell, 4*d+1
            for u in ((d,d+1,d+8) if ell == 1 else (d,)):
                f = map_table(d,u,3*t*b0+d)
                g = map_table(u,d,3*t*(4*u+1)+d)
                check(f[-1] == len(g)-1 and g[-1] == len(f)-1)
                tiles = [(f[x] if u != d else x, f[y] if u != d else y,
                          3*u+1 if w < h else 4*u+1,
                          4*u+1 if w < h else 3*u+1) for x,y,w,h in seed]
                original(d,ell,u,1,False,False,False,tiles)
                original(d,ell,u,d+1,True,True,True,tiles)
    for k in (21,81,313,1024,4096):
        d = 2**k+1
        for ell in (1,d//2,d):
            for u in ((d,d**2) if ell == 1 else (d,)):
                for t,f in product((0,1),repeat=2):
                    original(d,ell,u,2**(k+3)+1,bool(t),bool(f),True,None)
    for args in ((137,32,7,9,65),(138,30,7,9,65),(137,29,7,9,65),
                 (137,30,7,7,65),(3*6*13+2,43,10,13,78)):
        check(paper.decide(*args) is None)
    for bad in (False,0,-1,1.0,None,"9"):
        try:
            paper.decide(137,30,7,bad,65)
        except ValueError:
            continue
        raise ValueError("invalid parameter accepted")
    print("All checks passed")
    for k,v in sorted(counts.items()):
        print(k,v)


if __name__ == "__main__":
    run()
