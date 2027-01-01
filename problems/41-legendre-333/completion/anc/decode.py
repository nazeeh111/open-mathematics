"""Decode length-333 signs from differences 37 apart and check all lags.

Each input entry is (a_i-a_{i+37})/2 or (b_i-b_{i+37})/2.
There is no alphabet restriction on the integer input. With no arguments
run controls, including the six examples that split into two fillings.
"""
from itertools import product,combinations
from pathlib import Path
from math import comb
import sys,json
if not __debug__:raise RuntimeError("Assertions required.")

def delta(x,s):return [u-x[(i+s)%len(x)]for i,u in enumerate(x)]
def profile(x,m):return [sum(x[i::m])for i in range(m)]
def totals(x,y):
    n=len(x)
    assert len(y)==n
    return [sum(x[i]*x[i-s]+y[i]*y[i-s]for i in range(n))for s in range(n)]
def signs(a,b):
    # Independent walk around the cycle using ordinary integer products.
    assert len(a)==len(b)==333 and all(t in {-1,1}for t in a+b)
    assert sum(a)==sum(b)==1
    c=[]
    for d in range(333):
        s=0
        for i in range(333):
            j=(i+d)%333
            s+=a[i]*a[j]+b[i]*b[j]
        c.append(s)
    return c

def partial(d):
    # A primitive for each column, started at zero. If a column does
    # not close, there is no cyclic primitive.
    primitive=[0]*333
    for j in range(37):
        u=0
        for k in range(j,333,37):
            primitive[k]=u
            u-=d[k]
        if u:return None
    return primitive

def counts(v):
    q=[x%9 for x in profile(v,37)]
    zero=[i for i,x in enumerate(q)if not x]
    n,r=divmod(167-sum(q),9)
    if r or not 0<=n<=len(zero):return (zero,[])
    return (zero,( [x+9*int(j in full)for j,x in enumerate(q)]
                 for full in combinations(zero,n) ))

def restore(v,k):
    shifts=[divmod(x-y,9)for x,y in zip(k,profile(v,37))]
    assert not any(r for a,r in shifts)
    return [2*(a+shifts[i%37][0])-1 for i,a in enumerate(v)]

def decode(a,b,diagnostic=False):
    if not all(type(x)is list and len(x)==333 and all(type(j)is int for j in x)for x in (a,b)):
        raise ValueError("Supply two rows of 333 integers.")
    v,w=partial(a),partial(b)
    if v is None or w is None:return []
    c=totals(a,b)
    required=[167*(2*int(s==0)-int(s in (37,296)))for s in range(333)]
    if not diagnostic and c!=required:return []
    i,p=counts(v);j,q=counts(w)
    if len(i)+len(j)>7:return []
    result=[]
    for k,l in product(p,q):
        if totals(k,l)!=[1670]+[1503]*36:continue
        x,y=restore(v,k),restore(w,l)
        if diagnostic and any(abs(t)!=1 for t in x+y):continue
        assert delta(x,37)==[2*t for t in a] and delta(y,37)==[2*t for t in b]
        series=signs(x,y)
        assert all(2*series[s]-series[s-37]-series[(s+37)%333]==4*c[s] for s in range(333))
        assert (series==[666]+[-2]*332)==(c==required)
        if result:assert series==result[0]['correlations']
        result.append(dict(signs=[x,y],correlations=series,accepted=c==required))
    assert len(result)<=2
    return result

def encode(a):
    assert len(a)==333 and all(abs(x)==1 for x in a)
    return [x//2 for x in delta(a,37)]

def control():
    from switch import examples
    n=0
    for pair,twin,table in examples():
        ds=list(map(encode,pair))
        assert ds==list(map(encode,twin))
        assert decode(*ds)==[]
        both=decode(*ds,diagnostic=True)
        assert len(both)==2 and all(z['correlations']==table and not z['accepted']for z in both)
        assert all(any(z['signs']==p for z in both)for p in [pair,twin])
        n+=1
    assert n==6
    zero=[0]*333;bad=[1]+zero[1:]
    assert not decode(bad,zero) and not decode(zero,zero,diagnostic=True)
    # This non-binary primitive has the correct column sums. It cannot
    # satisfy the increment equations. The signs at constant columns
    # are the only places where a choice of zero or nine can matter.
    dx=ds[0][:]
    dx[0]+=10;dx[37]-=10
    assert not decode(dx,ds[1]) and not decode(dx,ds[1],diagnostic=True)
    assert max(comb(i,j)for i in range(8)for j in range(i+1))==35
    print("Six double fillings and rejection controls passed.")
if __name__=='__main__':
    if len(sys.argv)==1:control()
    elif len(sys.argv)==2:
        a,b=json.loads(Path(sys.argv[1]).read_text())
        print(json.dumps(decode(a,b)))
    else:raise SystemExit('Provide an input JSON path, or no arguments for the examples.')
