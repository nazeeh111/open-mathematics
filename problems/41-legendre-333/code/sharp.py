"""A sharp length-111 example, evaluated with integer arithmetic only.

This is not a length-333 sign certificate. The all-lag test below is
for two words in the four-letter alphabet {-3,-1,1,3}.
"""
import json
from math import gcd
from pathlib import Path
from itertools import product
from fibers import ways

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

E=Path(__file__).resolve().parents[1]/'evidence'
S=((-1,-1,3),(-11,-5,17))
MINIMUM=2137897782059550012611589077680589901295772119220097839504105233920


def example():
    pair=json.loads((E/'sharp-111.json').read_text())
    assert type(pair) is list and len(pair)==2
    for x in pair:
        assert type(x) is list and len(x)==111 and sum(x)==1
        assert all(type(i)is int and i in (-3,-1,1,3) for i in x)
    return pair


def lags(x):
    n=len(x)
    a=[0]*n
    for i,u in enumerate(x):
        for j,v in enumerate(x):
            a[(j-i)%n]+=u*v
    return a


def group(x):
    n=len(x)
    assert sum(x)==1
    center=sum(i*u for i,u in enumerate(x))%n
    return [g for g in range(1,n)if gcd(g,n)==1 and
        all(u==x[(center+g*(i-center))%n] for i,u in enumerate(x))]


def mixed(c):
    coords=lambda t,j:c[(37*t+75*j)%111]
    out=[]
    for j in range(37):
        assert coords(1,j)==coords(2,j)
        v,r=divmod(coords(0,j)-coords(1,j),4)
        assert not r
        out.append(v)
    return out


def bound(x,y):
    # The switch is on the first projected word in rows t=0,1.
    def join(f,g):
        h={}
        for i,a in f.items():
            for j,b in g.items():
                if i+j<=1336:
                    h[i+j]=min(h.get(i+j,a*b),a*b)
        return h
    def part(w,first):
        state={0:1}
        for t in range(3):
            row=w[t::3]
            s=sum(row)
            g={}
            for a,b in product(range(-21,22,2),repeat=2):
                c=s-a-b
                if not a<=b<=c<=21:continue
                d=3*(a*a+b*b+c*c)-s*s
                if d>1336:continue
                n=ways(row,(a,b,c))
                if first and t!=2:n=max(0,n-9)
                g[d]=min(g.get(d,n),n)
            state=join(state,g)
        if first:
            state={d:max(0,n//4-3**33)for d,n in state.items()}
        return state
    return join(part(x,True),part(y,False))[1336]


def verify():
    a,b=example()
    assert [group(a),group(b)]==[[1,38],[1]]
    assert [sum(abs(u)==1 for u in a[t::3]) for t in range(3)]==[33,33,24]
    assert all(a[(75*j)%111]==a[(75*j+37)%111]for j in range(37))
    c,d=map(lags,(a,b))
    assert [x+y for x,y in zip(c,d)]==[662]+[-6]*110
    assert group(c)==group(d)==[1,38,73,110]
    for v,s in zip([a,b],S):
        assert tuple(sum(v[i::3])for i in range(3))==s
        w=[sum(v[i::37])for i in range(37)]
        assert group(w)==[1] and group(lags(w))==[1,36]
    t=mixed(c)
    assert t[0]==64
    assert all(t[pow(2,k,37)]==(-13,6,2)[k%3]for k in range(36))
    assert mixed(d)==[103]+[-x for x in t[1:]]
    # Compute the orbit, allowing the unique relation among the 37 powers.
    orbit=set()
    for g in range(1,37):
        v=tuple(t[(g*j)%37]-t[0]for j in range(37))
        orbit.add(v)
    assert len(orbit)==3
    n=bound(a,b)
    assert n==MINIMUM and n>=2**220
    print('Length 111, exact cubic degree. Proper lifts with trivial groups and a failed unit lag:',n)


if __name__=='__main__':verify()
