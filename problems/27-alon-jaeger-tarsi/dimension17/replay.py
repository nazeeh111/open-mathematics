"""Integer certificates for the one-extra-form system at 14 and order 17."""
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import json


def read(name, dims):
    data = json.loads(Path(__file__).with_name(name).read_text())
    if (len(data) != len(dims) or any(len(v) != l for v, l in zip(data, dims))
            or any(type(x) is not int for row in data for x in row)):
        raise ValueError("Multiplier format")
    return data


def kraw(n):
    return [[sum((-1)**h * 4**(i-h) * comb(a,h) * comb(n-a,i-h)
                 for h in range(i+1)) for a in range(n+1)] for i in range(n+1)]


def extra():
    n, m = 14, 15
    q = 5**n
    s = 10**32
    u, v, y = read("extra14.json", (15, 16, 240))
    if u[0] or v[0]:
        raise ValueError("Margin padding")
    A, B = kraw(n), kraw(m)
    IJ = list(product(range(n+1), range(m+1)))
    Y = dict(zip(IJ, y))
    floor = sum(u[i]*A[i][0] for i in range(n+1))
    for a, b in IJ:
        r = sum(Y[i,j]*A[i][a]*B[j][b] for i,j in IJ) - u[a] - v[b]
        if not a+b:
            floor += r - q*Y[a,b]
        elif a and b:
            if 9 <= a+b < n+m:
                floor += min(0, r) * min(A[a][0], B[b][0])
            if a+b >= 5:
                floor += min(0, s*int(a+b == 5) - q*Y[a,b]) * min(5*A[a][0], B[b][0])
    values = []
    for rho in range(5, m+1):
        z = sum(v[j]*(B[j][0]+4*B[j][rho]) for j in range(m+1))
        if z % 5:
            raise ValueError("Nonintegral column margin")
        values.append(floor + z//5 + 4*(s*int(rho == 5) - q*Y[0,rho]))
    if min(values) != 30521279935147250757592541871882240 or min(values) <= 305*s:
        raise ValueError("Rank fourteen")
    print("Extra form, rank 14, minimum over 11 relations", min(values), "/", s)


def graph():
    n, s = 17, 10**30
    u, v = read("split-ten.json", (18, 153))
    if u[0]:
        raise ValueError("Margin padding")
    pairs = list(combinations_with_replacement(range(1,n+1), 2))
    K = kraw(n)
    low = sum(u[i]*K[i][0] for i in range(1,n+1))
    for (i,j), y in zip(pairs, v):
        low += y*K[i][0]*K[j][0]
        if i+j >= 5:
            low += min(0, s*int(i+j == 5)-5**n*y)*min(K[i][0], K[j][0])
    for a,b in pairs:
        if a+b < 10 or a == b == n:
            continue
        r = sum(y*(K[i][a]*K[j][b]+int(a != b)*K[i][b]*K[j][a])
                for (i,j),y in zip(pairs, v)) - u[a] - int(a != b)*u[b]
        low += min(0, r)*min(K[a][0], K[b][0])
    if low != 170031433148585931125038208760320 or low <= 170*s:
        raise ValueError("Order seventeen")
    print("Order 17, symmetric five-count", low, "/", s)


def ordinary():
    c = [3577469822178200,-1026174338463400,220972579252280,-67327021302430,
         13226345830592,-3853536299620,1219825805040,0,190939230480,
         43069192096,23554552120,4232261485,1112109470,0,12803882]
    K = kraw(26)
    f = [sum(a*row[j] for row,a in zip(K,c)) for j in range(27)]
    if c[5] >= 0 or min(c[6:]) < 0 or max(f[9:26]) > 0:
        raise ValueError("Rank-twelve signs")
    a, b = c[0]*5**12-f[0], -c[5]*5**12
    if a*2982613235 != b*1064949506608 or a <= 356*b:
        raise ValueError("Rank twelve")
    print("Two surplus labels, rank 12", a, "/", b)


def ten_points():
    """Two disjoint collinear triples whose complement contains no triple."""
    pts = [p for p in product(range(5), repeat=3) if next(filter(bool, p), 0) == 1]
    lines = [sum(1 << i for i,p in enumerate(pts) if sum(a*b for a,b in zip(h,p)) % 5 == 0)
             for h in pts]
    frame = [(1,0,0), (0,1,0), (0,0,1), (1,1,1)]
    first = sum(1 << pts.index(p) for p in frame)
    count, smallest = 0, 10000
    for more in combinations([i for i,p in enumerate(pts) if p not in frame], 6):
        mask = first | sum(1 << i for i in more)
        if any((mask & line).bit_count() >= 4 for line in lines):
            continue
        triples = [mask & line for line in lines if (line & mask).bit_count() == 3]
        good = sum(1 for a,b in combinations(triples, 2)
                   if not a & b and all(h & (a | b) for h in triples))
        count += 1
        smallest = min(smallest, good)
    if count != 5978 or smallest < 1:
        raise ValueError((count, smallest))
    print("Ten-point plane sets", count, "minimum partitions", smallest)


if __name__ == "__main__":
    extra()
    ordinary()
    graph()
    ten_points()
