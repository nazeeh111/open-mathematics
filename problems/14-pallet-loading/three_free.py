"""Construct the exact threshold packing for normalized spare area three.

solve_three(A,B,u,v,n) returns a Decision with one of three statuses
'integral', 'fractional', 'impossible'. Each array lists its origin,
total dimensions, tile dimensions and multiplicity in units of one half.
Regular tilings use multiplicity two. Python 3.10+, standard library.
"""
from itertools import product
from math import gcd
from typing import NamedTuple
from three_gap import fractional


class Decision(NamedTuple):
    status: str
    arrays: list


MIDDLE = {
    1: ((0,0,50,21,5,7), (0,21,7,80,7,5),
        (7,21,28,15,7,5), (7,36,15,14,5,7),
        (7,50,14,15,7,5), (7,65,35,21,5,7),
        (7,86,35,15,7,5), (21,51,15,14,5,7),
        (22,36,14,15,7,5), (35,21,15,14,5,7),
        (36,35,7,30,7,5), (42,66,15,35,5,7),
        (43,35,35,21,5,7), (43,56,35,10,7,5),
        (50,0,28,35,7,5), (57,66,21,35,7,5)),
    -1: ((0,0,90,14,5,7), (0,14,49,25,7,5),
         (0,39,20,35,5,7), (20,39,28,35,7,5),
         (48,40,15,14,5,7), (48,54,14,20,7,5),
         (49,14,20,21,5,7), (49,35,21,5,7,5),
         (62,55,35,14,5,7), (62,69,35,5,7,5),
         (63,40,7,15,7,5), (69,14,21,20,7,5),
         (70,34,20,21,5,7), (90,0,7,55,7,5)),
}


def _transpose(arrays):
    if arrays is None:
        return None
    return [(y,x,h,w,d,c,z) for x,y,w,h,c,d,z in arrays]


def _fill(L,a,b):
    m = a * (L * pow(a,-1,b) % b)
    if m > L:
        return None
    return m, L-m


def _box(x,y,W,H,a,b):
    if W == 0 or H == 0:
        return []
    assert min(W,H) > 0
    for u,v in ((a,b),(b,a)):
        if W % u == H % v == 0:
            return [(x,y,W,H,u,v,2)]
    if H % (a*b) == 0:
        m,n = _fill(W,a,b)
        return [(x,y,m,H,a,b,2),(x+m,y,n,H,b,a,2)]
    assert W % (a*b) == 0
    return _transpose(_box(y,x,H,W,a,b))


def _extend(W,H,w,h,gs,a,b):
    return gs + _box(w,0,W-w,h,a,b) + _box(0,h,W,H-h,a,b)


def _arms(W,H,r,s,L,D,a,b):
    R,U = W-L-r,H-D-s
    return (_box(0,0,L+r,D,a,b)+_box(L+r,0,R,D+s,a,b)
            + _box(L,D+s,R+r,U,a,b)+_box(0,D,L,U+s,a,b))


def _core(N,D,a,b,x=0,y=0):
    """Opposite signs, N = D+1, width N+3D and height 3N+D."""
    if D > N:
        return _transpose(_core(D,N,b,a,y,x))
    assert N-D == 1 and N % a == D % b == 0
    boxes = [(j*D,j*N,N,D) for j in range(4)]
    for j in range(3):
        boxes.append((j*D,j*N+D,D,(3-j)*N))
        boxes.append((N+j*D,0,D,(j+1)*N))
    return [g for i,j,w,h in boxes for g in _box(i+x,j+y,w,h,a,b)]


def _middle(N,D,a,b):
    sign = N-D
    ts = MIDDLE[sign]
    if sign < 0:
        ts = [(y,x,h,w,d,c) for x,y,w,h,c,d in ts]
    a0, b0 = (5,7) if sign > 0 else (7,5)
    N0, D0 = (15,14) if sign > 0 else (14,15)
    def change(z, vertical):
        i,j = (sign*z)%a0, (sign*z)%b0
        assert i <= (1 if vertical else 3) and j <= (3 if vertical else 1)
        k,r = divmod(z-j*N0+i*D0,35)
        assert not r
        return j*N-i*D+k*a*b
    result = []
    for x,y,w,h,u,v in ts:
        X,Y = change(x,False),change(y,True)
        U,V = change(x+w,False)-X,change(y+h,True)-Y
        c,d = (a,b) if u==a0 else (b,a)
        result.append((X,Y,U,V,c,d,2))
    return result


def _signs(W,H,m):
    for z in (1,-1):
        r,s = z*W%m,z*H%m
        if r*s == 3:
            yield z,r,s


def _aligned(W,H,a,b,sa,sb):
    r,s = (sa*W)%a,(sa*H)%a
    p = a*b
    if sa == sb:
        w,h = 2*p+sa*r,2*p+sa*s
    else:
        if sa > 0:
            return _aligned(W,H,b,a,sb,sa)
        w,h = (2*a*(z*pow(a,-1,b)%b)-z for z in (r,s))
    if W < w or H < h:
        return None
    return _extend(W,H,w,h,_arms(w,h,r,s,(w-r)//2,(h-s)//2,a,b),a,b)


def _cross(W,H,a,b,sa,sb):
    if sa != sb and sa > 0:
        return _cross(W,H,b,a,sb,sa)
    if (sa*W)%a == 1:
        return _transpose(_cross(H,W,a,b,sa,sb))
    p = a*b
    if sa != sb:
        N = a*pow(a,-1,b)
        D = N-1
        w,h = N+3*D,3*N+D
        if W < w or H < h:
            return None
        gs = _core(N,D,a,b)
    else:
        if min(a,b) == 4:
            # The other sign at modulus four gives an aligned test.
            return None
        N = a*((sa*pow(a,-1,b))%b)
        D = N-sa
        if max(2*N,2*D)>p:
            return _transpose(_cross(H,W,b,a,sb,sa))
        w = N-3*D+(2 if 3*D<p else 3)*p
        h = 3*N-D+2*p
        if W < w or H < h:
            return None
        if 3*D < p:
            x,y = p-3*D,p-D
            gs = _core(N,D,a,b,x,y)
            for i,j,U,V in ((0,0,p+N,y),(0,y,x,p+3*N)):
                gs += _box(i,j,U,V,a,b)+_box(w-i-U,h-j-V,U,V,a,b)
        else:
            gs = _middle(N,D,a,b)
    return _extend(W,H,w,h,gs,a,b)


def _strict(W,H,a,b):
    for sa,r,s in _signs(W,H,a):
        for sb,u,v in _signs(W,H,b):
            if r == u:
                gs = _aligned(W,H,a,b,sa,sb)
            else:
                gs = _cross(W,H,a,b,sa,sb)
            if gs is not None:
                return gs
    return None


def _small(W,H,a,b):
    if b == 1:
        n = W*H-3
        q,r = divmod(n,W)
        return _box(0,0,W,q,a,b)+_box(0,q,r,1,a,b)
    if b == 2:
        # W and H are odd. Fill all but one cell, then omit a tile.
        gs = _box(0,0,W-1,H,2,1)+_box(W-1,0,1,H-1,1,2)
        x,y,w,h,u,v,_ = gs.pop()
        return gs + _box(x,y,w-u,h,u,v)+_box(x+w-u,y,u,h-v,u,v)
    if b == 3:
        if W % 3:
            return _transpose(_small(H,W,a,b))
        if H < a:
            return None
        if a == 1:
            return _box(0,0,W-3,H,a,b)+_box(W-3,0,3,H-1,a,b)
        return _box(0,0,W-3,H,a,b)+_box(W-3,0,3,H-1,a,b)
    for sign,r,s in _signs(W,H,b):
        if r == 1:
            return _transpose(_small(H,W,a,b))
        P,Q = (W-3*sign)//b,(H-sign)//b
        if a == 1:
            if sign == 1:
                return _box(0,0,W-3,H,a,b)+_box(W-3,0,3,H-1,a,b)
            if P < 2 or Q < 2:
                return None
            return _arms(W,H,3,1,b-3,b-1,a,b)
        if a == 2:
            if P < 2 or Q < 2:
                return None
            w,h = 2*b+3*sign,2*b+sign
            return _extend(W,H,w,h,_arms(w,h,3,1,(w-3)//2,(h-1)//2,a,b),a,b)
        if sign == 1:
            if H == 1:
                return None
            if W == 3:
                return _box(0,0,3,H-1,a,b)
            h = H if H%3==0 else (3-(b%3))*b+1
            if H < h:
                return None
            return (_box(0,0,W-3,h,a,b)+_box(W-3,0,3,h-1,a,b)
                    + _box(0,h,W,H-h,a,b))
        c = b % 3
        if P < 4 or Q < 2*c:
            return None
        if P >= 6:
            w,h = 6*b-3,2*c*b-1
            gs = _arms(w,h,3,1,3*b-3,c*b-1,a,b)
            gs += _box(0,h,w,H-h,a,b)+_box(w,0,W-w,H,a,b)
            return gs
        if c == 1:
            w,h = 4*b-3,4*b-1
            return _extend(W,H,w,h,_core(b,b-1,b,a),a,b)
        if P == 5 and Q >= 8:
            return fractional(b,Q)
        return None
    return None


def solve_three(A,B,u,v,n):
    """Return an integral packing, an optimal fractional one, or impossible."""
    if any(type(m) is not int or m < 1 for m in (A,B,u,v,n)):
        raise ValueError('Expected five positive integers.')
    g = gcd(u,v)
    W,H = A//g,B//g
    a,b = sorted((u//g,v//g))
    if W*H != n*a*b+3:
        raise ValueError('Expected exactly three units of normalized spare area.')
    gs = _strict(W,H,a,b) if a >= 4 else _small(W,H,a,b)
    if gs is None:
        return Decision('impossible',[])
    flag = 'integral' if all(z==2 for *_,z in gs) else 'fractional'
    return Decision(flag,[(x*g,y*g,w*g,h*g,c*g,d*g,z) for x,y,w,h,c,d,z in gs])


def verify(A,B,u,v,n,answer):
    """Check a positive certificate, including the fractional-only family tag.

    The negative status carries no grids and cannot pass this verifier.
    Grid coordinates, dimensions and multiplicities must be exact integers.
    """
    if any(type(m) is not int or m < 1 for m in (A,B,u,v,n)):
        return False
    g = gcd(u,v)
    W,H = sorted((A//g,B//g))
    a,b = sorted((u//g,v//g))
    if W*H != n*a*b + 3:
        return False
    if type(answer) not in (Decision,tuple,list) or len(answer) != 2:
        return False
    kind, gs = answer
    if type(kind) is not str or kind not in ('integral','fractional'):
        return False
    if type(gs) not in (tuple,list) or not 1 <= len(gs) <= 28:
        return False
    for row in gs:
        if type(row) not in (tuple,list) or len(row) != 7:
            return False
        if any(type(value) is not int for value in row):
            return False
    if kind == 'integral':
        if len(gs)>20 or any(z!=2 for *_,z in gs):
            return False
    else:
        q,r = divmod(H+1,b)
        if a!=3 or b%3!=2 or W!=5*b-3 or r or q<8 or q%3!=2:
            return False
    X, Y = {0,A}, {0,B}
    count = 0
    for x,y,w,h,c,d,z in gs:
        if (c,d) not in ((u,v),(v,u)) or min(x,y)<0 or x+w>A or y+h>B:
            return False
        if min(w,h,z)<1 or w%c or h%d or z>2:
            return False
        count += z*(w//c)*(h//d)
        X.update((x,x+w))
        Y.update((y,y+h))
    if count != 2*n:
        return False
    return all(sum(z for x,y,w,h,_,_,z in gs if x<=i<x+w and y<=j<y+h)<=2
               for i,j in product(sorted(X)[:-1], sorted(Y)[:-1]))
