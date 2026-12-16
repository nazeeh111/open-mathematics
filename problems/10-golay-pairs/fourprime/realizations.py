"""Build all 512 regular 64-modular pairs from the three signs of
Eliahou and Kervaire (Morfismos 7 (2003), Theorem 3.2.5). Check each
pair on ordinary integer signs, without either mask traversal.
"""

from hashlib import sha256
from itertools import product
from pathlib import Path
from argparse import ArgumentParser
import json

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def add(a,b):
    assert len(a)==len(b)
    return tuple(x+y for x,y in zip(a,b))


def minus(a):
    return tuple(-x for x in a)


def alt(a):
    return tuple(-x if i%2 else x for i,x in enumerate(a))


def reverse(a):
    return a[::-1]


def ek(p,a,b,c):
    k=(p-5)//8
    assert p==8*k+5
    u=[0]*(2*p)
    v=[0]*(2*p)
    for i in range(k):
        u[4*i:4*i+3]=[(-1)**i*x for x in (a,b,a)]
        j=4*(k+1+i)
        u[j:j+3]=[(-1)**(i+k)*x for x in (a,-b,a)]
    u[4*k:4*k+3]=[(-1)**k*x for x in (a,-b,-a)]
    for i in range(2*k+1):
        v[4*i+3]=c*(-1)**i
    v[p]=c
    h=add(u,v)
    g=reverse(add(u,minus(v)))
    return add(h,g),add(h,minus(g))


def shorter(p):
    for a,b,c in product((-1,1),repeat=3):
        x,y=ek(p,a,b,c)
        for u,v in ((x,y),(y,x)):
            yield u,v
            yield u,minus(v)
            yield u,reverse(v)
            yield u,minus(reverse(v))


def longer(a,b):
    for w in (1,len(a)):
        def fill(x):
            return sum((x[i:i+w]+(0,)*w for i in range(0,len(x),w)),())
        c,d=fill(a),reverse(fill(b))
        x,y=add(c,d),add(c,minus(d))
        for z in (y,minus(y)):
            yield x,z
            yield x,reverse(z)


def ordinary(x,y):
    assert len(x)==len(y) and set(x+y)<={-1,1}
    return tuple(sum(a*b+c*d for a,b,c,d in zip(x,x[k:],y,y[k:]))
                 for k in range(1,len(x)))


def sample(p):
    k=(p-5)//8
    small=set(shorter(p))
    assert len(small)==64
    for x,y in small:
        assert all(c==(32*(-1)**(i//4)*(k-i//4) if i%4==0 and i<4*k else 0)
                   for i,c in enumerate(ordinary(x,y),1))
    large={u for a,b in small for u in longer(a,b)}
    assert len(large)==512
    for x,y in large:
        values=ordinary(x,y)
        assert all(c%64==0 for c in values)
        assert all(c%128==0 for c in values)==(p==13)
        assert (not any(values))==(p==13)
    def report(pairs):
        def word(x):
            return ''.join('+' if i>0 else '-' for i in x)
        records=sorted(word(x)+' '+word(y)+'\n' for x,y in pairs)
        return dict(count=len(records),sha256=sha256(''.join(records).encode()).hexdigest(),
                    first=records[0].strip())
    print(p,len(small),len(large),flush=True)
    return dict(prime=p,shorter=report(small),longer=report(large))


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--publish',action='store_true')
    records=[sample(p) for p in (13,29,37,53,61)]
    f=Path(__file__).resolve().parent/'certified'/'regular.json'
    if ap.parse_args().publish:
        f.write_text(json.dumps(records,sort_keys=True,indent=2)+'\n')
    assert records==json.loads(f.read_bytes())
