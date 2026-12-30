"""Emit arithmetic comparisons for SupportReplay.lean. No project imports.

The finite references enumerate fitting pairs and orientation counts.
The large wall tests have an exact horizontal filling. The large count
tests use the unit square and boards of known area.
"""
from itertools import combinations, product
from json import dumps
from pathlib import Path
from random import Random
from re import findall
from sys import stderr


def emit(*args):
    print(dumps(args, separators=(",", ":")))


def rectangle_check():
    data = Path(__file__).with_name("PaperLayout.lean").read_text()
    groups = findall(r"(wide|tall) (\d+) (\d+) (\d+) (\d+)", data)
    assert len(groups) == 13
    boxes = []
    for kind, x, y, cols, rows in groups:
        a, b = (37, 26) if kind == "wide" else (26, 37)
        for i, j in product(range(int(cols)), range(int(rows))):
            boxes.append((int(x)+i*a, int(y)+j*b, a, b))
    assert len(boxes) == 1038
    pairs = 0
    for p, q, W, H, u, v in ((1,1,1189,841,37,26), (19,26,868,614,27,19),
                              (37,27,1189,841,37,26)):
        boxes = [tuple(t*p//q for t in row) for row in boxes]
        for x, y, a, b in boxes:
            assert (a, b) in ((u, v), (v, u))
            assert 0 <= x <= W-a and 0 <= y <= H-b
        for (x,y,a,b), (r,s,c,d) in combinations(boxes, 2):
            assert x+a <= r or r+c <= x or y+b <= s or s+d <= y
            pairs += 1
    print(f"Checked {len(groups)} grids, 1038 tiles and {pairs} pair comparisons "
          "across the original board and two successive changes.", file=stderr)


def wall(W, a, b, c, d):
    return max(i*c+j*d for i in range(W//a+1) for j in range((W-i*a)//b+1))


def allowed(n, c, d, e, budget):
    return {k for k in range(n+1) if k*c+(n-k)*d+e <= budget}


def interval(n, good):
    if not good:
        return n+1, 0
    lo, hi = min(good), max(good)
    assert len(good) == hi-lo+1
    return lo, hi


def valid(p):
    u, v, r, s, m = p
    return m > 0 and (v % m == 0 or r % m == 0) and (u % m == 0 or s % m == 0)


def probe_case(W, H, a, b, n, p, q):
    args = (W, H, a, b, n, *p, *q)
    if min(a, b) == 0 or not valid(p) or not valid(q):
        emit(*args, 0)
        return

    def test(u, v, r, s, m):
        X, Y = wall(W, a, b, u, v), wall(H, a, b, r, s)
        loss = min(X % m * (Y % m), (m-X % m)*(m-Y % m))
        return allowed(n, v*r, u*s, loss, X*Y)

    f, g = test(*p), test(*q)
    emit(*args, int(f.isdisjoint(g)), *interval(n, f), *interval(n, g))


def examples():
    sizes = [(1189,841,74,52,5,37,258), (1189,841,52,37,5,37,516),
             (1189,841,37,26,19,26,1038), (841,594,52,37,5,37,258),
             (841,594,37,26,10,37,518), (594,420,52,37,5,37,128),
             (594,420,37,26,10,37,258), (868,614,27,19,37,27,1038)]
    for W,H,a,b,c,d,capacity in sizes:
        u,v = c*a//d,c*b//d
        first,second = (u,v,u,v,u), (u,v,u,v,v)
        for T in (W, H):
            emit(T,a,b,u,v,wall(T,a,b,u,v))
        for n in (capacity,capacity+1):
            probe_case(W,H,a,b,n,first,second)
    left,right = (4,5,4,6,4), (4,7,4,6,4)
    for e in (1, 3, 2**512):
        a=2*e+1
        for n in (0, 14, 15, 16):
            probe_case(4*a+2*e,4*a+e,a,a+e,n,left,right)
    gap1,gap2 = (12,20,11,20,20), (3,6,4,6,6)
    for n in (34,35,36):
        probe_case(24,22,3,5,n,gap1,gap2)
    for t in (6, 3*2**127, 3*2**4096):
        for n in (34,35,36):
            probe_case(24*t+4,22*t+4,3*t,5*t+1,n,gap1,gap2)
        for n in (14,15):
            probe_case(14*t+3,13*t+3,3*t,4*t+1,n,left,right)
    factor=2**4096
    for n in (1038,1039):
        probe_case(1190*factor-1,842*factor-1,37*factor,26*factor,n,
                   (27,19,27,19,27),(27,19,27,19,19))
    for i in (0,1):
        a,b = (0,3) if i == 0 else (3,0)
        probe_case(14,13,a,b,15,left,right)


def generated():
    for W,a,b,c,d in product(range(24), range(1,8), range(1,8), range(7), range(7)):
        emit(W,a,b,c,d,wall(W,a,b,c,d))
    for n,c,d,e,t in product(range(9), range(6), range(6), range(4), range(36)):
        emit(n,c,d,e,t,*interval(n,allowed(n,c,d,e,t)))
    rng=Random(551426)

    def random_probe(invalid):
        m=rng.randrange(1,12)
        sides=[rng.randrange(1,32) for _ in range(4)]
        for i in (rng.choice((0,3)),rng.choice((1,2))):
            sides[i]=m*rng.randrange(4)
        if invalid == 1:
            m=0
        elif invalid == 2:
            sides[1]=sides[2]=1
            m=max(m,2)
        return (*sides,m)

    for _ in range(4096):
        W,H=rng.randrange(49),rng.randrange(49)
        a,b=rng.randrange(1,13),rng.randrange(1,13)
        n=max(0,W*H//(a*b)+rng.randrange(-5,6))
        probe_case(W,H,a,b,n,random_probe(rng.randrange(25)),random_probe(rng.randrange(25)))
    # Consecutive Fibonacci sides give long Euclidean descents. The board
    # length a*b fits exactly b copies of the first side, and costs = lengths.
    a,b=1,1
    for i in range(1,4097):
        a,b=b,a+b
        if i in (8,32,128,512,1024,2048,4096):
            emit(a*b,a,b,a,b,a*b)
            emit(a*b,b,a,b,a,a*b)
    p=(1,1,1,1,1)
    for bits in (256,1024,4096):
        W=H=1 << (bits//2)
        n=W*H
        emit(W,H,1,1,n,*p,*p,0,0,n,0,n)
        emit(W,H,1,1,n+1,*p,*p,1,n+2,0,n+2,0)


if __name__ == "__main__":
    rectangle_check()
    examples()
    generated()
