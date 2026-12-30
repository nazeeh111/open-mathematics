"""Exact checks for even_layers.py, using only the Python standard library."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

import even_layers as paper


counts = Counter()


def check(ok,*context):
    if not ok:
        raise ValueError(*context or ("failed even-layer audit",))


def one_axis(p):
    """Reconstruct the four lists by direct inversion, without residue formulas."""
    a,b,r,W = p.a,p.b,p.r,p.W
    K,L,V,B = p.masses
    T,U = [0]*W,[0]*W
    for i,j in product(range(a),range(p.c)):
        x = (i+1)*a+j*b
        check(T[x] == 0 and x%b == a-i and x%a == j)
        T[x] = F(2,p.D)
    for k in range(1,r+1):
        x = p.q*k*b
        check(U[x] == 0 and x%b == 0 and x%a == a-k)
        U[x] = V
    for idx,profile in enumerate(([L+z for z in T],[B-z for z in U],
                                  [K-z for z in T],[V+z for z in U])):
        long = idx < 2
        size = b if long else a
        running = 0
        starts = []
        for i,v in enumerate(profile):
            if i >= size:
                running -= starts[i-size]
            add = v-running
            check(add >= 0 and (i+size <= W or add == 0))
            starts.append(add)
            running += add
            check(add == p._prefix(i,long)[idx%2]-p._prefix(i-1,long)[idx%2])
            counts["interval starts"] += 1
    return T,U


def projections(p):
    """Exact active weights on the normalized axes, plus literal row charges."""
    r,f,q,t,a,b,W = p.r,p.f,p.q,p.t,p.a,p.b,p.W
    H = f*a+b
    E = a*a+1
    starts = [z for k in range(f+1) for z in p.row(k)]
    h,v = [0]*H,[0]*H
    for i,long,w in starts:
        j = i//p.scale
        n = a if long else b
        check(i%p.scale == 0 and 0 <= j <= H-n and w >= 0)
        for k in range(j,j+n):
            if long:
                h[k] += w
            else:
                v[k] += w
    check(sum(w for i,k,w in starts) == p.values[1])
    for x,y in zip(h,v):
        check(y <= a+b and x*b+y*a <= W and x*a+y*q <= a*q*t)
    z = F(b,E)
    ch,cv = [F(0)]*H,[F(0)]*H
    for i in (a-1,f*a+1):
        ch[i] = 1
    for k in range(1,f+1):
        ch[k*a] = z
    for k in range(1,f):
        for i in range(1,k):
            ch[k*a+i] = F(1,q)
        ch[(k+1)*a-1] = 1-z-F(k-1,q)
    for i in range(H):
        cv[i] = (q*ch[i]+(F(1,E) if i in (a-1,f*a+1) or a <= i <= f*a and i%a == 0 else 0))/F(a)
    for v0,w in ((ch,a),(cv,b)):
        check(min(sum(v0[i:i+w]) for i in range(H-w+1)) == 1)
    check(sum(max(x*i+y*((W-b*i)//a) for i in range(W//b+1))
              for x,y in zip(ch,cv)) == p.values[1])
    h,v = [0]*W,[0]*W
    column_total = 0
    for short,n in ((True,a*t),(False,r*q*t)):
        for i in range(n):
            j,w,mass = p.column(short,i)
            check(j%p.scale == 0 and w%p.scale == 0)
            j,w = j//p.scale,w//p.scale
            check(0 <= j <= W-w and w == (a if short else b) and mass > 0)
            for k in range(j,j+w):
                if short:
                    v[k] += mass
                else:
                    h[k] += mass
            column_total += mass
    check(column_total == p.target)
    for x,y in zip(h,v):
        check((x,y) in ((f,1),(f-F(f,r),2)))
    counts["projection positions"] += W+H


def price_check(p):
    """Literal cell prices at canonical dimensions in units of D*(f-2)."""
    a,b,W,q,r,f = p.a,p.b,p.W,p.q,p.r,p.f
    H = f*a+b
    price = [[0]*(W+1) for _ in range(H+1)]
    unit = p.D*(f-2)
    for x in range(W):
        P = r if x%b == 0 else 2*r-1
        Q = (2*r-1 if x%a < a-r else 2*r)-P
        price[a][x+1] = price[f*a+2][x+1] = P*(f-2)
        for k in range(1,f+1):
            price[k*a+1][x+1] = Q*(f-2)
        for k in range(1,f):
            for i in range(1,k):
                price[k*a+i+1][x+1] = P-Q
            price[(k+1)*a][x+1] = (f-1-k)*(P-Q)
    for y in range(1,H+1):
        for x in range(1,W+1):
            check(price[y][x] >= 0)
            price[y][x] += price[y-1][x]+price[y][x-1]-price[y-1][x-1]
    check(F(price[H][W],unit) == p.values[2])
    for w,h in ((a,b),(b,a)):
        low = min(price[y+h][x+w]-price[y][x+w]-price[y+h][x]+price[y][x]
                  for y in range(H-h+1) for x in range(W-w+1))
        check(low == unit)
        counts["literal placement prices"] += (W-w+1)*(H-h+1)
    g = p.scale
    for j in range(20):
        x,y = (j*37)%W,(j*13)%H
        X,Y = W-j%8,H-j%9
        if x > X or y > Y:
            continue
        v = F(price[Y][X]-price[Y][x]-price[y][X]+price[y][x],unit)
        args = (y,x,Y,X) if p.transpose else (x,y,X,Y)
        check(p.price(*(g*i for i in args)) == v)
        counts["price boxes"] += 1


def check_case(r,q,g,swap,big=False):
    f,t,a,b = 2*r-2,r+1,q+1,q+2
    W,H = q*t*b+1,f*a+b
    w,h = g*W+g-1,g*H+g-1
    A,B,x,y = (h,w,b*g,a*g) if swap else (w,h,a*g,b*g)
    N = (f*q+a)*t
    args = A,B,x,y,N
    p = paper.recognize(*args)
    check(p and paper.verify(*args,p))
    check(paper.decide(A,B,x,y,N-1) is True and paper.decide(*args) is False)
    check(paper.decide(A,B,x,y,N+1) is False)
    bits = paper.encode(*args,p)
    check(len(bits) == 2*max(args).bit_length() and paper.read(*args,bits) == p)
    for bad in (None,0,bits[:-1],bits+"1","x"+bits[1:],
                str(1-int(bits[0]))+bits[1:]):
        check(paper.read(*args,bad) is None)
        counts["invalid strings"] += 1
    for bad in (None,tuple(p),tuple.__new__(paper.Plan,()),p._replace(r=True),
                p._replace(q=q+1),p._replace(transpose=int(p.transpose))):
        check(not paper.verify(*args,bad))
        counts["invalid plans"] += 1
    counts["boards"] += 1
    counts["largest input field bits"] = max(counts["largest input field bits"],
                                               max(args).bit_length())
    counts["largest slot count bits"] = max(counts["largest slot count bits"],
                                              p.slots.bit_length())
    def check_box(i,j,u,v):
        check(0 <= i <= A-u and 0 <= j <= B-v and (u,v) in ((x,y),(y,x)))
    if big:
        for k in (0,N//3,N//2,N-2):
            check_box(*p.whole(k))
        for k in (0,1,p.slots//4,p.slots//2,p.slots//2+1,p.slots-1):
            i,j,u,v,m = p.weighted(k)
            check_box(i,j,u,v)
            cover = p.price(i,j,i+u,j+v)
            check(cover >= 1 and m >= 0 and (not m or cover == 1))
            check(p.price(i,j,i+u,j+v,single=True) >= 1)
            counts["large weighted queries"] += 1
        return
    T,U = one_axis(p)
    projections(p)
    price_check(p)
    whole = [p.whole(i) for i in range(N-1)]
    for point in whole:
        check_box(*point)
    for (i,j,c,e),(l,k,n,m) in combinations(whole,2):
        check(i+c <= l or l+n <= i or j+e <= k or k+m <= j)
    counts["whole tiles"] += N-1
    events = [[F(0)]*(W+1) for _ in range(H+1)]
    value = 0
    for k in range(p.slots):
        i,j,u,v,m = p.weighted(k)
        check_box(i,j,u,v)
        check(m >= 0)
        if not m:
            continue
        counts["positive slots"] += 1
        check(p.price(i,j,i+u,j+v) == 1)
        value += m
        if swap:
            i,j,u,v = j,i,v,u
        i,j,u,v = i//g,j//g,u//g,v//g
        events[j][i] += m
        events[j+v][i+u] += m
        events[j+v][i] -= m
        events[j][i+u] -= m
    check(value == p.values[2])
    for j in range(H):
        k = j//a
        for i in range(W):
            v = events[j][i]
            if i:
                v += events[j][i-1]
            if j:
                v += events[j-1][i]
            if i and j:
                v -= events[j-1][i-1]
            events[j][i] = v
            if 1 <= k <= f and j%a == 0:
                required = 1-F(T[i],f)
            else:
                required = 1-F(2*U[i],f) if k < f and k%2 else 1
            check(v == required and 0 <= v <= 1)
    counts["swept cells"] += W*H


def run():
    for r in range(3,7):
        for q in (2*r-2,2*r-1,2*r+1):
            check_case(r,q,1,False)
            check_case(r,q,11,True)
    for k in (31,127,511,1023,4095):
        for r in (3,2**k+5):
            for swap in (True,False):
                check_case(r,2**(k+2)+47,2**k+11,swap,True)
    for data in ((97,27,5,6),(98,26,5,6),(97,26,6,6),(25,10,3,4)):
        check(paper.decide(*data,1) is None)
    for bad in (None,-1,0,False,1.0,"9"):
        try:
            paper.decide(97,26,5,6,bad)
        except ValueError:
            continue
        raise ValueError("invalid input accepted")
    print("All exact checks passed")
    for key in sorted(counts):
        print(key,counts[key])


if __name__ == '__main__':
    run()
