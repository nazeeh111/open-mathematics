"""Check the residual assignment from the order-four calculation."""
from itertools import product
from math import prod
import quartic as q
from four import corr
SHAPE=(4,0,-15,3,13,-3,-1,1)
TRIPLES='111131033203311121112111222'
VALUES=[60,-7,9,5,-5,2,-8,-4,3,-6]
PRIMES=(6661,348429901987)
OPT=[[6661,2,1],[6661,12,1],[348429901987,4,-1],[348429901987,24,-1]]
INDEX=73891


def product37(a,b):
    return [sum(a[j]*b[i-j]for j in range(37))for i in range(37)]


def check_case(case,j,opt,flag,v,hits):
    assert tuple(case[:8])==SHAPE and j==INDEX and opt==OPT and not flag and hits==[14]
    B=prod(PRIMES)
    assert B==2320891577135407
    cols=[case[5:8]]+[None]*36
    for i in range(36):
        l=3*(i%9)
        cols[pow(2,i,37)]=[2*int(k)-3 for k in TRIPLES[l:l+3]]
    x=q.expand(q.entries(q.KEYS[case[0]]))
    y=q.WORDS[q.KEYS[case[0]]]
    assert list(map(sum,cols))==x
    assert list(map(sum,zip(*cols)))==list(case[2:5])
    # Mixed norms by direct convolution and absolute norm in the full cyclic ring.
    p=[(a-c)//2 for a,b,c in cols]
    r=[(b-c)//2 for a,b,c in cols]
    t=[167*(i==0)-a-b+c for i,(a,b,c)in enumerate(zip(corr(p),corr(r),product37(p,r)))]
    assert sum(t)==16 and t[0]==VALUES[0]
    assert all(t[pow(2,i,37)]==VALUES[1+i%9]for i in range(36))
    g=[1]+[0]*36
    for i in range(9):
        g=product37(g,[t[(k<<i)%37]for k in range(37)])
    assert len(set(g[1:]))==1 and g[0]-g[1]==B
    for p in PRIMES:
        q.prime(p)
        assert p%111==1
        z=q.root(p)
        pts={h for h in range(1,37)if sum(w*pow(z,h*i,p)for i,w in enumerate(t))%p==0}
        assert pts=={r*s%37 for l,r,b in opt if l==p for s in (1,-1)} and len(pts)==4
    assert corr(v).index(-B*B)==10
    # Delta*T = D^2.  F=(1-Z^10)*D(Z)^2 modulo two.
    f=[i&1 for i in product37(t,v[-14:]+v[:-14])]
    assert sum(f)%2==0
    bit=sum(f[(12+20*j)%37]for j in range(1,19))%2
    assert bit==0 and y[6]==7
    triples=[(a,b)for a,b in product((-3,-1,1,3),repeat=2)if a+2*b==y[6]]
    assert triples==[(1,3)] and all((a-b)//2%2!=bit for a,b in triples)
    return f
