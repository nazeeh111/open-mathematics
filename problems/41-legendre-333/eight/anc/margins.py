"""Check all fourteen retained margins, then bound every alignment.
No reliance on the arithmetic sieve here. Its output is checked separately.
"""
from pathlib import Path
import json
if not __debug__:raise RuntimeError("Enable assertions.")
HERE=Path(__file__).resolve().parent


def ac(a):
    return [sum(v*a[i-s] for i,v in enumerate(a)) for s in range(len(a))]


def dist(a,b,sign):
    return [sum(abs(v-sign*b[k-i]) for i,v in enumerate(a))//2 for k in range(37)]


def prescribed_codes():
    data=json.loads((HERE/'pairs.json').read_bytes())
    assert len(data)==14
    seen=set()
    for i,(p,m,lower,agree) in enumerate(data):
        assert len(p)==8 and len(m)==37
        assert all(type(v) is int for v in p+m)
        assert all(0<=v<37 for v in p) and not set(p[:4])&set(p[4:])
        n=[p[:4].count(j)-p[4:].count(j) for j in range(37)]
        assert sum(n)==0 and sum(map(abs,n))==8
        a=[v+w for v,w in zip(m,n)]
        b=[v-w for v,w in zip(m,n)]
        assert sum(a)==sum(b)==1 and all(v%2 and abs(v)<=9 for v in a+b)
        ca,cb=ac(a),ac(b)
        assert [x+y for x,y in zip(ca,cb)]==[650]+[-18]*36
        # Independently minimize over the full signed affine group.
        images={tuple(e*n[(u*j+r)%37] for j in range(37))
                for e in (1,-1) for u in range(1,37) for r in range(37)}
        assert len(images)==2*36*37 and min(images) not in seen
        seen.add(min(images))
        for row in (ca,cb):
            fixed=[u for u in range(1,37)
                   if all((w-row[j*u%37])%3==0 for j,w in enumerate(row))]
            assert fixed==[1,36]
        # Even across the two words no two orbits of powers agree.
        assert all(any((w-cb[j*u%37])%3 for j,w in enumerate(ca))
                   for u in range(1,37))
        assert lower==min(dist(a,b,1)) and agree==min(dist(a,b,-1))
        yield i,p,m,lower,agree


def character():
    # A unit sum has exactly these two length-37 margins up to
    # translation and exchange. Negation of indices fixes both.
    r={i*i%37 for i in range(1,37)}
    a=[1]+[3 if j in r else -3 for j in range(1,37)]
    b=[1]+[-u for u in a[1:]]
    assert a[:0:-1]==a[1:] and b[:0:-1]==b[1:]
    assert [x+y for x,y in zip(ac(a),ac(b))]==[650]+[-18]*36
    d=dist(a,b,1)
    h=dist(a,b,-1)
    assert d[0]==108 and h[0]==1 and set(h[1:])=={57} and min(d)==54
    return min(d),max(d),min(h[1:]),max(h[1:])


def verify():
    c=list(prescribed_codes())
    assert min(k for i,p,m,k,h in c)==42 and min(h for i,p,m,k,h in c)==41
    options=[d for d in range(0,334,2)if abs((333-2*d)+1)<=16]
    assert options==list(range(160,176,2))
    print('Fourteen margins, all column stabilizers checked.')
    print('Bounds in the original orientation',options[0],options[-1],
          'and the reflected orientation',42,333-41)
    print('Quadratic character margin distances and off-center agreements',character())


if __name__=='__main__':verify()
