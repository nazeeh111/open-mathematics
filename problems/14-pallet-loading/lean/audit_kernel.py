"""Generate arithmetic and geometry checks for KernelReplay.lean.

Small instances use direct profile enumeration and exhaustive cell
search. The two-vacancy examples use the explicit eleven grids. The
very long thin examples test the quotient and empty-word rejection.
"""
from functools import cache
from itertools import product
from math import gcd
from random import Random
import json
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def discrepancy(W, H, m):
    r, s = W % m, H % m
    return min(r*s, (m-r)*(m-s))


def filling(h, a, b):
    return (h*pow(a, -1, b) % b)*a <= h


def gap(a, b, K):
    # Exhaustive Farey neighbors, independent of the accelerated search.
    from fractions import Fraction
    inv = pow(b, -1, a)
    lower = max(Fraction(q*inv//a, q) for q in range(1, 2*K+1))
    upper = min(Fraction(q*inv//a+1, q) for q in range(1, 2*K+1))
    return lower.denominator, upper.denominator


def changed(W, H, a, b, n, K):
    if b <= 2*K:
        return W,H,a,b,n
    if a <= 2*K:
        c, d = a, 2*K+1+(b-2*K-1) % a
    else:
        q, r = gap(a, b, K)
        c, d = q+r, 2*q+r
    def axis(x):
        j = x % b
        if j > K:
            j -= b
        if a == c:
            return j + (x-j)//b*d
        i = x % a
        if i > K:
            i -= a
        t, r = divmod((x-j)//b-(i-j)*pow(b,-1,a),a)
        assert r == 0
        return j + d*((i-j)*pow(d,-1,c)+t*c)
    L, M = axis(W), axis(H)
    count, rest = divmod(L*M-K,c*d)
    assert rest == 0 and count > 0
    return L,M,c,d,count


YES = (1,1,1,1,1)
NO = (1,1,1,1,2)


def kernel(z):
    W,H,a,b,n = z
    g = gcd(a,b)
    a,b = sorted((a//g,b//g))
    W,H = W//g,H//g
    K = W*H-n*a*b
    result = None
    if K < 0 or max(discrepancy(W,H,a),discrepancy(W,H,b)) > K:
        result = False
    elif K == 0:
        result = filling(W,a,b) and filling(H,a,b)
    else:
        W,H,a,b,n = changed(W,H,a,b,n,K)
        W,H = max(W,H),min(W,H)
        p = a*b
        if a == b:
            result = True
        elif H >= 3*p and W >= 30*a*p:
            result = max(discrepancy(W,H,a),discrepancy(W,H,b)) <= K
        elif H < 3*p:
            m = H//a+b
            duration = 2*(2*m+H//p*(4*m+4))
            removed = max(0, W//p-(K+1)*(duration+6))
            if removed and not filling(H,a,b):
                result = False
            else:
                W -= removed*p
                n -= removed*H
    if result is None:
        return max(1,K), (W,H,a,b,n), 2
    return max(1,K), YES if result else NO, int(result)

def brute(z):
    W,H,a,b,n = z
    if W*H < n*a*b:
        return None
    @cache
    def visit(sky, count):
        if count == 0:
            return "10"*(W*H-sum(sky))
        y = min(sky)
        x = sky.index(y)
        for w,h,symbol in ((a,b,"00"),(b,a,"01")):
            if x+w<=W and y+h<=H and max(sky[x:x+w]) == y:
                after = sky[:x]+(y+h,)*w+sky[x+w:]
                tail = visit(after,count-1)
                if tail is not None:
                    return symbol+tail
        if W*H-sum(sky) > count*a*b:
            tail = visit(sky[:x]+(y+1,)+sky[x+1:],count)
            if tail is not None:
                return "10"+tail
    return visit((0,)*W,n)


def send(z, word="", accept=False):
    K, q, kind = kernel(z)
    data = [*z,K,*q,kind,int(accept),*map(int,word)]
    print(json.dumps(data,separators=(",",":")))


def family(t):
    return 2*t*t+t+1,2*t*t+3*t+2,t,t+1,4*t*t+4*t+5


def opening():
    # The kernel orients the longer board wall horizontally. These
    # rectangles are written on 56 by 67 and then transposed.
    rect = [(0,0,36,25),(0,25,20,42),(20,25,6,5),(20,30,5,12),
            (20,42,36,25),(25,31,6,5),(25,36,5,6),(26,25,5,6),
            (30,37,6,5),(31,25,5,12),(36,0,20,42)]
    origins = {}
    cells = set()
    for x,y,w,h in rect:
        a,b = (6,5) if w%6 == 0 and h%5 == 0 else (5,6)
        for i in range(x,x+w,a):
            for j in range(y,y+h,b):
                origins[j,i] = "00" if b==5 else "01"
                for cell in product(range(j,j+b),range(i,i+a)):
                    assert cell not in cells
                    cells.add(cell)
    assert len(cells)==3750 and len(origins)==125
    for cell in set(product(range(67),range(56))) - cells:
        origins[cell]="10"
    return "".join(v for _,v in sorted(origins.items(),key=lambda pair:pair[0][::-1]))


def main():
    rng = Random(552901)
    for W,H in product(range(1,8),repeat=2):
        for a,b in ((1,1),(1,2),(2,1),(2,2),(2,3),(3,4),(4,5),(5,3)):
            n = max(1,W*H//(a*b)+rng.randrange(-1,2))
            z = W,H,a,b,n
            _,q,tag = kernel(z)
            word = brute(q)
            feasible = brute(z) is not None
            assert (word is not None)==feasible,(z,q)
            send(z,(word or "") if tag==2 else "",feasible)
            if feasible and tag==2:
                send(z,word+"0")
                send(z,word[:-2])
                send(z,"11"+word[2:])
    data = opening()
    assert len(data)==254
    for t in (100,2**2200):
        z = family(t)
        assert kernel(z)==(2,(67,56,5,6,125),2)
        send(z,data,True)
    # This scaled, reversed case has nonzero discarded wall remainders.
    W,H,a,b,n=family(100)
    send((W*91+90,H*91+40,b*91,a*91,n),data,True)
    send(family(100),data[:-4])
    for t in (5,100,2**512):
        p=t*(t+1)
        send((p+1,p+1,t,t+1,p+2))
    for scale in (1000,2**256,2**1024):
        # Period removal and a long instance with the arithmetic yes branch.
        W = 6*scale+1
        send((W,7,2,3,W*7//6))
        send((W,5,2,3,W*5//6))
        W,H = 6*scale+1,6*scale+1
        z = W,H,2,3,W*H//6
        assert kernel(z)[2]==1
        send(z,"",True)
        send(z,"00")


if __name__ == "__main__":
    main()
