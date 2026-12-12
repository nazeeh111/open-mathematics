"""Exact ordinary and seven-position certificates. Standard library only."""
from itertools import product
from pathlib import Path
import json
from ten_cover import kraw, shell

def read(name, size):
    y = json.loads(Path(__file__).with_name(name + ".json").read_text())
    if type(y) != list or len(y) != size or not all(type(v) is int for v in y):
        raise ValueError(name)
    return y

def ordinary(t):
    n = 2*t+2
    scale = 10**32
    y = read(f"bound{t}", n+1)
    lower = 0
    for j in range(n+1):
        primal = scale*int(t == 9 and j == n) - sum(
            c*kraw(n,i,j) for i,c in enumerate(y))
        dual = scale*int(t == 10 and j == 5) + 5**t*y[j]
        if j == 0:
            lower += primal + dual
        if j >= 8 and (t == 9 or j < n):
            lower += min(0,primal)*5**t
        if j >= 5:
            lower += min(0,dual)*5**(n-t)
    if lower <= (648 if t == 10 else 0)*scale:
        raise ValueError("Insufficient ordinary bound")
    print(t, lower, scale)

def types(slope):
    first = (1,1,0,0,1,1,1)
    second = (0,0,1,1,1,1,slope)
    for a,b,c,d,e in product(range(5), repeat=5):
        rep = (0,a,0,b,c,d,e)
        h = [0]*8
        for u,v in product(range(5), repeat=2):
            h[sum((x+u*y+v*z)%5 != 0 for x,y,z in zip(rep,first,second))] += 1
        yield tuple(h)

def split():
    scale = 10**35
    zero = (1,0,0,0,0,12,4,8)
    cells = list(product(range(8),range(16)))
    y = read("split10-7", len(cells)+17)
    transform = dict(zip(cells,y))
    primal, dual = y[-17:-9], y[-9:-1]
    lower = y[-1]
    for i in range(8):
        lower += primal[i]*5**3*sum(c*kraw(7,i,a) for a,c in enumerate(zero))
        lower += dual[i]*5**5*shell(7,i)
    for a,b in cells:
        r = scale*int((a,b)==(7,15)) - primal[a] - sum(
            c*kraw(7,i,a)*kraw(15,j,b) for (i,j),c in transform.items())
        if a+b == 0:
            lower += r
        if a+b >= 8:
            lower += min(0,r)*5**10
    histograms = set().union(*(set(types(s)) for s in (2,3,4)))
    for j in range(16):
        for h in histograms:
            if (j == 0 and h == zero) or (j >= 2 and not any(h[:max(0,5-j)])):
                r = sum(c*(5**10*transform[i,j]-dual[i]) for i,c in enumerate(h))
                lower += min(0,r-y[-1]*int(j==0))*5**10
    if lower <= 0:
        raise ValueError("Insufficient split bound")
    print("split",lower,scale)

if __name__ == "__main__":
    ordinary(9)
    ordinary(10)
    split()
