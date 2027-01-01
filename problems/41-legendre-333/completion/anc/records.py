"""Check both coverage tables. This does not replace the two enumerations."""
import json
import lzma
from collections import Counter
from pathlib import Path
from functools import cache
from itertools import product

from shapes import orbit,shapes
from bands import allkeys
from square import records
if not __debug__:raise RuntimeError('Enable assertions.')
HERE=Path(__file__).resolve().parent

def table(name):
    return json.loads(lzma.decompress((HERE/(name+'.json.xz')).read_bytes()))

def totals(data):
    return list(map(sum,zip(*data,strict=True)))

@cache
def triangles():
    keys={u:n for u,n,ok in shapes()if ok}
    assert len(keys)==7195 and sum(keys.values())==171640
    first={};second={};changes=Counter()
    for row1,row2 in table('triangles'):
        u,v=tuple(row1[:5]),tuple(row2[:5])
        a,b=row1[5:],row2[5:]
        assert u not in first and v not in second and u in keys
        images=set(orbit(u))
        assert min(images)==u and len(images)==keys.pop(u)
        assert v==max(images,key=lambda r:(*r[2:],*r[:2]))
        assert len(a)==12 and len(b)==9
        assert all(type(z)is int for z in row1+row2)
        assert int(a[0]>0)==b[0] and a[1:3]==b[1:3] and a[7]==b[6]
        assert a[1]>=a[2]>=a[3]>=a[4]>=a[5]>=0 and a[6]>=a[7]>=a[8]>=0
        assert b[1]>=b[2]>=b[3]>=b[4]>=0 and b[5]>=b[6]>=0
        assert a[10]==a[11]==b[8]==0
        if b[0]:
            assert not any(a[1:]+b[1:])
        if not b[0] and not a[1]:assert u[2:]==(2,1,36)
        changes[tuple(x!=y for x,y in zip([a[3],a[5],a[6]],b[3:6]))]+=1
        first[u]=a;second[v]=b
    assert not keys
    assert changes==Counter({(False,False,False):7079,(True,True,True):111,(True,False,False):5})
    assert Counter(a[1]for a in first.values())==Counter({0:5359,262143:977,262144:20,262145:836,524288:3})
    assert totals(first.values())[1:]==[482082675,30096697,1652227,1652227,1507277,27068121088,2341,285,290,0,0]
    assert totals(second.values())==[5356,482082675,30096697,1652116,1507167,27066368000,2341,376,0]
    return first,second

@cache
def repeated():
    a={};b={}
    for key,v,w in table('repeated'):
        k=tuple(key)
        assert k not in a and len(v)==6 and len(w)==5
        assert all(type(i)is int and i>=0 for i in v+w)
        assert v[1:]==sorted(v[1:],reverse=True) and w[1:]==sorted(w[1:],reverse=True)
        assert v[-1]==w[-1]==0
        a[k]=v;b[k]=w
    assert set(a)==set(allkeys())==set(records())and len(a)==630
    assert totals(a.values())==[698295953,124164148,110239910,3,0,0]
    assert totals(b.values())==[829870071,175833010,723,0,0]
    assert {key for key,r in a.items()if r[3]}=={(0,s,1)for s in (4,9,12)}
    return a,b

def report(pairs):
    for name,data in pairs:
        print(name,len(data),'rows',totals(data.values()))
if __name__=='__main__':
    import sys
    from shapes import audit
    audit()
    report(zip(('conic','directions'),triangles()))
    if '--triangles' not in sys.argv:
        report(zip(('bands','square'),repeated()))
