"""Compare the two normalization conventions on the 9-projections of 121 and 211.

This includes the separate compression examples of the C741 notes.
An odd cyclic word and its mate are tested by ordinary integer lags.
"""
from collections import Counter,defaultdict
from itertools import product
import graphs,json
from pathlib import Path
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

def corr(v):
    return tuple(sum(t*v[(i+s)%len(v)] for i,t in enumerate(v)) for s in range(len(v)))


def check(x,y):
    assert len(x)==len(y) and sum(x)==sum(y)==1
    assert all(u+v==668*(s==0)-666//len(x)
               for s,(u,v)in enumerate(zip(corr(x),corr(y))))


def examples():
    a=(-17,5,-3,1,5,-3,11,5,-3)
    b=(-7,3,-1,1,3,-1,1,3,-1)
    check(a,b)
    orbits=sorted({tuple(sorted({j,j*10%37,j*26%37}))for j in range(37)})
    def unpack(v):
        x=[0]*37
        for group,t in zip(orbits,v,strict=True):
            for j in group:x[j]=t
        return x
    check(unpack((1,3,1,-1,3,-1,-3,-1,3,-3,-1,1,-1)),
          unpack((1,3,-1,1,-1,5,3,-5,3,-5,-5,5,-3)))
    return a,b


def rep(x,y,independent):
    def row(v,u,l):
        return tuple(v[(u*i+l)%9] for i in range(9))
    if independent:
        def least(v):
            return min(row(v,u,l) for u in (1,-1) for l in (0,3,6))
        a,b=least(x),least(y)
        return (a,b) if graphs.power(a)<graphs.power(b) else (b,a)
    return min(tuple(sorted((row(x,u,l),row(y,u,l))))
               for u in (1,-1)for l in (0,3,6))


def all_labels(required):
    e=Path(__file__).resolve().parents[1]/'evidence'
    labels={121:set(),211:set()}
    mask=(1<<333)-1
    def stats(v):
        d=sum(1<<i for i,x in enumerate(v)if x==-1)
        assert set(v)=={-1,1} and sum(v)==1 and d.bit_count()==166
        assert all(v[i]==v[h*i%333]for i in range(333))
        return (tuple(sum(v[j::9])for j in range(9)),
                tuple(sum(v[j::37])for j in range(37)),
                [((d<<s|d>>(333-s))&mask&d).bit_count()for s in range(333)])
    def images(w,u):
        for a,d in product((1,-1),(0,3,6)):
            yield stats([w[(u*a*i+37*d)%333]for i in range(333)])
    chi=(0,)+tuple(1 if pow(i,18,37)==1 else -1 for i in range(1,37))
    margins=tuple((1,)+tuple(3*sign*z for z in chi[1:])for sign in (1,-1))
    for h,(a,b) in json.loads((e/'graphs.json').read_bytes()):
        for x,y,u in ((a,b,1),(b,a,298)):
            for p,q in product(images(x,u),images(y,u)):
                if (p[0],q[0])in labels[h]:continue
                assert (p[1],q[1])==margins
                lags=[4*(j+k)-662 for j,k in zip(p[2],q[2])]
                assert lags[0]==666
                failed=[i for i,z in enumerate(lags)if i and z!=-2]
                assert failed and all(i%3 and i%37 for i in failed)
                for d in (1,3,9,37,111):
                    assert all(sum(lags[j::d])==668*(not j)-666//d for j in range(d))
                labels[h].add((p[0],q[0]))
    assert labels[121]==required==labels[211]


def verify():
    # For r divisible by three the available signs are one
    # singleton plus twelve triples, otherwise 37 independent signs.
    fixed=sorted({s+3*(12-2*k)for s in (-1,1)for k in range(13)})
    free=range(-21,22,2)
    groups=defaultdict(list)
    for a,b,d,e in product(fixed,fixed,free,free):
        c=1-a-b-3*(d+e)
        if c not in fixed or a*a+b*b+c*c+3*(d*d+e*e)>594:continue
        x=(a,d,e,b,d,e,c,d,e)
        groups[corr(x)].append(x)
    pairs=set()
    for key,xs in groups.items():
        target=tuple(668*(i==0)-74-t for i,t in enumerate(key))
        for v in product(xs,groups.get(target,())):pairs.add(v)
    assert sum(map(len,groups.values()))==4089 and len(groups)==328
    assert examples() in pairs
    assert len(pairs)==1296 and all((y,x)in pairs for x,y in pairs)
    one=Counter(rep(x,y,False)for x,y in pairs)
    two=Counter(rep(x,y,True)for x,y in pairs)
    def mark(v):
        t=[i for i in (0,3,6)if v[i]%6==5]
        assert len(t)==1
        return t[0]
    assert Counter(mark(x)==mark(y) for x,y in one)=={True:36,False:72}
    assert len(one)==108 and set(one.values())=={12}
    assert len(two)==19
    keys={(graphs.canonical(x),graphs.canonical(y))for x,y in two}
    assert keys==graphs.census()
    assert all(x==rep(*x,False)for x in one)
    assert all(x==rep(*x,True)for x in two)
    splits=Counter(rep(x,y,True)for x,y in one)
    assert all(two[k]==12*v for k,v in splits.items())
    assert Counter(splits.values())=={3:2,6:17}
    all_labels(pairs)
    print("Graph margins",sum(map(len,groups.values())),len(groups),
          len(pairs),len(one),len(two),sorted(Counter(splits.values()).items()))


if __name__=='__main__':verify()
