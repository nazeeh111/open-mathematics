"""Exact weighted packing with free deficit four, still below the short side.

A rectangle is (x, y, width, height, tile width, tile height, multiplicity)
where multiplicity is in units of one half. The verifier uses only integers.
Run with Python 3.10 or later.
"""
from itertools import product
from collections import Counter

SEED = (
    (0, 0, 15, 16, 5, 8), (0, 0, 64, 5, 8, 5),
    (0, 5, 40, 16, 5, 8), (0, 16, 16, 20, 8, 5),
    (0, 21, 32, 15, 8, 5), (15, 0, 24, 15, 8, 5),
    (16, 15, 32, 5, 8, 5), (16, 20, 15, 16, 5, 8),
    (31, 21, 8, 15, 8, 5), (32, 20, 15, 16, 5, 8),
    (39, 0, 40, 8, 5, 8), (39, 8, 40, 5, 8, 5),
    (39, 23, 40, 8, 5, 8), (39, 31, 40, 5, 8, 5),
    (40, 5, 24, 10, 8, 5), (40, 13, 8, 10, 8, 5),
    (47, 21, 16, 15, 8, 5), (48, 13, 15, 8, 5, 8),
    (48, 15, 15, 8, 5, 8), (63, 13, 16, 10, 8, 5),
    (63, 16, 16, 20, 8, 5), (64, 0, 15, 16, 5, 8),
)

HALF_CELLS = ((15,15), (31,20), (39,13), (39,14),
              (39,21), (39,22), (47,20), (63,15))


def dimensions(b, j):
    if type(b) is not int or type(j) is not int or b < 8 or b % 5 != 3 or j < 2:
        raise ValueError('Expected b=8+5t with integer t>=0, and integer j>=2.')
    return 5*j*b-1, 5*b-4, j*(5*b-4)-1


def move(z, b):
    return z + ((z+7)//8)*(b-8)


def pack(b, j):
    W, H, n = dimensions(b, j)
    answer = []
    for x, y, w, h, a0, b0 in SEED:
        X, Y = move(x,b), move(y,b)
        u, v = move(x+w,b)-X, move(y+h,b)-Y
        answer.append((X,Y,u,v,b if a0==8 else 5,b if b0==8 else 5,1))
    if j>2:
        answer += [(10*b-1,0,5*(j-2)*b,3*b-4,b,5,2),
                   (10*b-1,3*b-4,5*(j-2)*b,2*b,5,b,2)]
    return answer


def verify(b, j, arrays):
    W, H, n = dimensions(b, j)
    if type(arrays) not in (list,tuple) or len(arrays)>24:
        return False
    X, Y = {0,W}, {0,H}
    count = 0
    for box in arrays:
        if type(box) not in (list,tuple) or len(box)!=7 or any(type(m) is not int for m in box):
            return False
        x,y,w,h,c,d,m=box
        if (c,d) not in {(5,b),(b,5)} or not 1<=m<=2:
            return False
        if min(w,h)<=0 or w%c or h%d or min(x,y)<0 or x+w>W or y+h>H:
            return False
        count += m*(w//c)*(h//d)
        X.update((x,x+w))
        Y.update((y,y+h))
    if count!=2*n:
        return False
    cells={(move(x,b),move(y,b)) for x,y in HALF_CELLS}
    for x,y in cells:
        X.update((x,x+1))
        Y.update((y,y+1))
    for i,l in product(sorted(X)[:-1],sorted(Y)[:-1]):
        z=sum(m for x,y,w,h,c,d,m in arrays if x<=i<x+w and y<=l<y+h)
        if z != 2-int((i,l) in cells):
            return False
    return True


ORDINARY = (
    (0, 0, 15, 8, 5, 8), (0, 23, 15, 8, 5, 8),
    (16, 5, 15, 8, 5, 8), (16, 28, 15, 8, 5, 8),
    (24, 13, 15, 8, 5, 8), (0, 8, 16, 15, 8, 5),
    (0, 31, 16, 5, 8, 5), (15, 0, 24, 5, 8, 5),
    (15, 23, 16, 5, 8, 5), (16, 13, 8, 10, 8, 5),
    (31, 7, 8, 5, 8, 5), (31, 21, 8, 15, 8, 5),
)


def ordinary(b,j):
    W,H,n = dimensions(b,j)
    gs = []
    for x,y,w,h,u,v in ORDINARY:
        X,Y = move(x,b),move(y,b)
        U,V = move(x+w,b)-X,move(y+h,b)-Y
        gs.append((X,Y,U,V,b if u==8 else 5,b if v==8 else 5))
    gs += [(5*b-1,0,5*(j-1)*b,3*b-4,b,5),
           (5*b-1,3*b-4,5*(j-1)*b,2*b,5,b)]
    return gs


def check_ordinary(b,j):
    W,H,n = dimensions(b,j)
    gs = ordinary(b,j)
    count = 0
    for i,(x,y,w,h,u,v) in enumerate(gs):
        assert min(x,y)>=0 and min(w,h)>0 and x+w<=W and y+h<=H
        assert (u,v) in ((5,b),(b,5)) and w%u==0 and h%v==0
        assert all(x+w<=X or X+U<=x or y+h<=Y or Y+V<=y
                   for X,Y,U,V,_,_ in gs[:i])
        count += w*h//(u*v)
    assert count==n-1
    return count-((j-1)*H)


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable the audit checks.')
    counts = Counter((x+i,y+l) for x,y,w,h,_,_ in SEED
                     for i,l in product(range(w),range(h)))
    assert counts == {c: 2-int(c in HALF_CELLS) for c in product(range(79),range(36))}
    print('Seed: 2,836 full cells and 8 half-loaded cells, weight 71.')
    seen=0
    for t,j in product([0,1,2,3,7,13,2**1024],[2,3,8,17,89,2**2048]):
        b = 8+5*t
        W,H,n = dimensions(b,j)
        gs=pack(b,j)
        assert verify(b,j,gs)
        assert check_ordinary(b,j)==5*b-6
        assert not verify(b,j,gs+gs[:1])
        assert not verify(b,j,[(float(gs[0][0]),*gs[0][1:])]+gs[1:])
        assert W*H-5*b*n==4 and n-j*(3*b-4)==2*j*b-1
        seen += 1
    print(seen,'fractional and ordinary layouts with bit lengths up to',W.bit_length(),H.bit_length(),n.bit_length())


if __name__=='__main__':
    main()
