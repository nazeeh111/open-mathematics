"""Second check of the simultaneous length-nine and length-111 lifts.

No search, counting formula, symmetry routines or imports from the other
proof code. Enumerate mixed columns by formal multiplication in two variables.
"""
from collections import Counter
from functools import cache
from itertools import product
import json
from math import gcd
from pathlib import Path
import sys


def require(ok):
    if not ok:
        raise ValueError("margin verification failed")


def available():
    # Magnitudes at most 21 follow from the three-class energy 446.
    v=set()
    for i,j in product(range(-21,22,2),repeat=2):
        k=1-i-j
        if i<=j<=k<=21:
            v.add((i,j,k))
    sq=lambda x:sum(i*i for i in x)
    return {(a,b) for a,b in product(v,repeat=2) if sq(a)<sq(b) and sq(a)+sq(b)==446}


def inspect(a,b):
    require(len(a)==len(b)==111)
    for s in range(111):
        u=sum(x[i]*x[(i+s)%111] for x in (a,b) for i in range(111))
        require(u==(-6 if s else 662))
    qr={i*i%37 for i in range(1,37)}
    for t,x in enumerate((a,b)):
        require(all(type(i) is int and abs(i) in {1,3} for i in x))
        require(sum(x)==1)
        y=[sum(x[i::37]) for i in range(37)]
        character=[1]+[(-1)**t*(3 if i in qr else -3) for i in range(1,37)]
        special=sorted(sum(a[s::3]) for s in range(3))==[-5,-5,11]
        require(y[0]==1 and (y!=character)==special)
        if special:
            # At 256 only the differences between the t-rows are H9-fixed.
            for j in range(111):
                require(x[j]-x[(j+37)%111]==x[j*7%111]-x[(j*7+37)%111])
        require(all(x[i]==x[10*i%111] for i in range(111)))


def bound_sym(x):
    # Check every affine multiplier by searching cyclic rotations directly.
    both=bytes(j+3 for j in x+x)
    stab={k for k in range(111) if gcd(k,111)==1 and
          bytes(x[(k*i)%111]+3 for i in range(111)) in both}
    require(stab=={1,10,100} or stab=={1,10,100,73,64,85})
    # Sum fixed-label counts over all prime-order subgroups. Each mixed
    # orbit has at most three possible labels.
    units={u for u in range(1,333) if gcd(u,333)==1 and u%111 in stab}
    subs={tuple(sorted({pow(u,i,333) for i in range(k)}))
          for u in units for k in (2,3) if u!=1 and pow(u,k,333)==1}
    total=0
    for h in subs:
        if 112 in h:continue
        orbits={min(i*(k%111)%111 for k in h) for i,v in enumerate(x) if abs(v)==1}
        total+=3**len(orbits)
    return total


@cache
def sizes(row):
    poly={(0,0):1}
    for x in row:
        valid=[(i,j) for i,j,k in product((-1,1),repeat=3) if i+j+k==x]
        h=Counter()
        for (i,j),n in poly.items():
            for u,v in valid:
                h[i+u,j+v]+=n
        poly=h
    require(sum(poly.values())==3**sum(abs(t)==1 for t in row))
    s=sum(row)
    # Use ordered triples and their actual energy, including any unrealizable
    # triples with coefficient zero.
    out={}
    for u,v in product(range(-21,22,2),repeat=2):
        w=s-u-v
        if abs(w)>21:continue
        key=u*u+v*v+w*w
        if key>594:continue
        z=poly.get((u,v),0)
        out[key]=min(out.get(key,z),z)
    return out


def each(row,switch):
    result={0:1}
    for k in range(3):
        data=sizes(tuple(sorted(row[k::3])))
        out={}
        for i,v in result.items():
            for j,w in data.items():
                if i+j<=585:
                    n=v*max(0,w-(9 if switch and k<2 else 0))
                    out[i+j]=min(n,out.get(i+j,n))
        result=out
    bad=bound_sym(row)
    return {i:max(0,n//(4 if switch else 1)-bad) for i,n in result.items()}


def join(a,b):
    return min(u*b[594-e] for e,u in a.items() if 594-e in b)


def lower(pair):
    a,b=pair
    inspect(a,b)
    return max(join(each(a,True),each(b,False)),join(each(a,False),each(b,True)))


def verify(data):
    expected=available()
    require(len(expected)==9)
    out=[]
    for pair in data:
        mark=tuple(tuple(sorted(sum(x[s::3])for s in range(3)))for x in pair)
        require(mark in expected)
        expected.remove(mark)
        z=lower(pair)
        require(z>=2**217)
        print(*mark,z.bit_length()-1,z)
        out.append(z)
    require(not expected)
    return out


if __name__=="__main__":
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'evidence'/'blocks.json'
    verify(json.loads(path.read_text()))
