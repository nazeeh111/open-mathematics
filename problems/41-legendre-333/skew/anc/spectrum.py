"""Check the small group and angle calculations for the skew spectrum."""
from itertools import product
from math import gcd
from prior import read,projected,fold,enc
from verify import B


def triples():
    v = set()
    for d in range(1,16,2):
        for e,f in product(range(-21,22,2),repeat=2):
            g = 1-e-f
            if e<=f<=g and 1+2*d*d+e*e+f*f+g*g==446:
                v.add((d,e,f,g))
    assert v=={(5,-13,-1,15),(11,-9,-1,11)}
    assert all(2*(1+3*d*d)%37 != 668%37 for d,*_ in v)
    assert all((1+3*d*d)%37 not in (1,667%37) for d,*_ in v)


def spectrum():
    triples()
    assert pow(3,9,148)==147 and 6**2%37==36
    assert {i for i in range(1,37) if pow(i,4,37)==1}=={1,36,6,31}
    assert {j for j in range(333) if gcd(j,333)==1 and j*j%333 in (1,332)}=={1,73,260,332}
    assert all(a%9 not in (5,2) for a in (-3,-1,1,3))
    assert all(abs(u-v)<6 for u,v in product((-2,0,2),repeat=2))
    doc = read()
    data = [(enc(b),fold(a,37)[1]) for k,t,a,b in projected(doc)]
    assert data==[(s,-5) for s in B]
    counts = set()
    for hi,lo,small in product((36,108),(9,12,18,36),(2,6,18)):
        if hi==36 and lo!=36:
            continue
        if lo in (9,18) and small!=2:
            continue
        for both in (False,True):
            if both and small!=2:
                continue
            counts.add(1+2*(1+3+hi+lo)+small*(2-int(both)))
    assert min(counts)==155 and max(counts)==333
    print('column 1 at both inputs', [j for s,j in data])
    print('power count lower bound',min(counts))


if __name__=='__main__':
    spectrum()
