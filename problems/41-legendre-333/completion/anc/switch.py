"""Check each pair of full signs at every shift, with and without the switch."""
from pathlib import Path
import json,sys
if not __debug__:raise RuntimeError("Enable assertions.")
HERE=Path(__file__).resolve().parent
S=(0,1,2,4)

def totals(a,n):return [sum(a[t::n])for t in range(n)]

def by_products(a):
    return [sum(x*a[(i+d)%len(a)]for i,x in enumerate(a))for d in range(len(a))]

def by_differences(a):
    # Each pair of distinct negative sites is counted in both directions.
    n=len(a)
    support=[i for i,x in enumerate(a)if x==-1]
    count=[0]*n
    for j in support:
        for i in support:count[(j-i)%n]+=1
    return [n-4*len(support)+4*c for c in count]

def word(a):
    assert len(a)==333 and all(type(i)is int and i in (-1,1)for i in a)
    assert sum(a)==1
    v=by_products(a)
    assert v==by_differences(a) and v[0]==333
    return v

def switch(x):
    return [-v if j%37 in S else v for j,v in enumerate(x)]

def verify_pair(rows,margins=None):
    a,b=rows
    x,y=totals(a,37),totals(b,37)
    if margins is not None:assert [x,y]==margins
    assert [x[t]for t in S]==[9,9,-9,-9]
    z=switch(x)
    assert by_products(x)==by_products(z)
    twin=switch(a)
    ca,cb,cc=word(a),word(b),word(twin)
    assert sum(c!=d for c,d in zip(a,twin))==36
    assert totals(twin,37)==z and ca==cc
    assert all(a[i]==twin[i] for i in range(333)if i%37 not in S)
    c=[u+v for u,v in zip(ca,cb,strict=True)]
    return twin,c,[d for d in range(1,333)if c[d]!=-2]

def orbit(v):
    images={tuple(v[(t+i*u)%37]for i in range(37))for u in range(1,37)for t in range(37)}
    assert len(images)==37*36
    return min(images)

def profiles():
    records=json.loads((HERE/'margins.json').read_bytes())
    assert len(records)==6
    orbits=set();pairs=set();stored=set()
    for j,x,y in records:
        assert max(abs(x[i]) for i in range(37) if i not in S)<9
        assert max(map(abs,y))<9
        for u in (x,switch(x)):
            assert sum(u)==sum(y)==1 and all(v%2 and abs(v)<=9 for v in u+y)
            assert [a+b for a,b in zip(by_products(u),by_products(y))]==[650]+[-18]*36
            p,q=orbit(u),orbit(y)
            orbits.update([p,q])
            pairs.add(tuple(sorted((p,q))))
            stored.update([tuple(u),tuple(y)])
    assert len(orbits)==len(stored)==16 and len(pairs)==12
    return records

def examples():
    controls=json.loads((HERE/'signs.json').read_bytes())
    for k,((j,x,y),sample) in enumerate(zip(profiles(),controls,strict=True),1):
        assert len(sample)==2 and set(''.join(sample))=={'+','-'}
        a,b=([1 if s=='+' else -1 for s in r]for r in sample)
        twin,c,fail=verify_pair([a,b],[x,y])
        assert totals(a,9)==totals(twin,9)
        for d in (1,3,9,37):
            p,q=by_products(totals(a,d)),by_products(totals(b,d))
            assert all(r+s==668*(i==0)-666//d for i,(r,s)in enumerate(zip(p,q)))
        assert all(c[i]==-2 for i in range(37,333,37))
        assert fail
        print(k,'case',j,'passed',332-len(fail),'failed',len(fail),'first',fail[0],c[fail[0]])
        yield [[a,b],[twin,b],c]

if __name__=='__main__':
    if len(sys.argv)==1:
        assert len(list(examples()))==6
    elif len(sys.argv)==2:
        original=json.loads(Path(sys.argv[1]).read_bytes())
        twin,values,bad=verify_pair(original)
        print(json.dumps(dict(switched=[twin,original[1]],combined=values,failed=bad,accepted=not bad)))
    else:raise SystemExit("Use no arguments for controls or give a two-word JSON file.")
