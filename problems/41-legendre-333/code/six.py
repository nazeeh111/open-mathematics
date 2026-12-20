"""All normalized order-six invariant projected pairs of length 111."""
from itertools import product,permutations
from collections import defaultdict
from lift import check, project, wide
from pathlib import Path
import json
import sys


def coset():
    ix=[6]*37
    for k in range(36):
        ix[pow(2,k,37)]=k%6
    return ix


INDEX=coset()


def sequence(word):
    return [word[INDEX[i%37]][i%3] for i in range(111)]


def rows(sign):
    # The normalized central triples give (-2,0,2) off-center totals in each row.
    center=(3,-1,-1) if sign==1 else (1,1,-1)
    triples=[t for t in product((-3,-1,1,3),repeat=3) if sum(t)==3]
    assert len(triples)==10
    neg=[tuple(-v for v in t) for t in triples]
    lists=(triples,neg)*3 if sign==1 else (neg,triples)*3
    lookup=defaultdict(list)
    for x,y,z in product(*lists[3:]):
        lookup[x[0]+y[0]+z[0],x[1]+y[1]+z[1]].append((x,y,z))
    for a,b,c in product(*lists[:3]):
        for tail in lookup[-2-a[0]-b[0]-c[0],-a[1]-b[1]-c[1]]:
            yield (a,b,c)+tail+(center,)


def keys(t):
    dot=[[a*x+b*y+c*z for x,y,z in t] for a,b,c in t]
    return tuple(sum(dot[INDEX[j]][INDEX[(j+d)%37]] for j in range(37))
                 for d in (1,2,4,8,16,32))


def rotate(t,k):
    return t[k:6]+t[:k]+t[6:]


def catalog():
    first=defaultdict(list)
    for t in rows(1):
        first[keys(t)].append(t)
    solutions=set()
    raw=0
    profiles=set()
    count=0
    for u in rows(-1):
        count+=1
        q=keys(u)
        profiles.add(q)
        for t in first.get(tuple(-6-x for x in q),()):
            check(sequence(t),sequence(u))
            raw+=1
            solutions.add(min((rotate(t,k),rotate(u,k)) for k in (0,2,4)))
    assert sum(map(len,first.values()))==count==26511
    assert (len(first),len(profiles),raw,len(solutions))==(26448,26439,27,9)
    return sorted(solutions)


def labelled(cases):
    """Restore one fixed ordering of the two character margins."""
    result=set()
    expected=[1]+[3 if pow(j,18,37)==1 else -3 for j in range(1,37)]
    weights={}
    def options(q):
        for p in permutations(range(3)):
            x=tuple(q[INDEX[j%37]][p[j%3]] for j in range(111))
            if x not in weights:
                weights[x]=tuple(sum(x[j]*x[j-d] for j in range(111))for d in range(56))
            yield x
    other=[1]+[-u for u in expected[1:]]
    for a,b in cases:
        for j in range(6):
            x,y=rotate(a,j),rotate(b,j)
            if j%2:x,y=y,x
            for w,v in product(options(x),options(y)):
                assert project(w,37)==expected and project(v,37)==other
                assert all(c+d==668*(k==0)-6 for k,(c,d) in enumerate(zip(weights[w],weights[v])))
                result.add((w,v))
    assert len(result)==1944
    print('Ordered H6 projections for fixed character margins',len(result))


if __name__=="__main__":
    out=catalog()
    for k,(x,y) in enumerate(out):
        a,b=sequence(x),sequence(y)
        assert project(a,3)==[-9,-1,11] and project(b,3)==[-11,1,11]
        print(k,wide(a),wide(b))
    if len(sys.argv)==2:
        Path(sys.argv[1]).write_text(json.dumps(out, separators=(',',':'))+'\n')
