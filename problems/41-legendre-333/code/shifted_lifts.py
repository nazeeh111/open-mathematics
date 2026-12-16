"""Sign examples above all ten shifted residue classes at length 37."""
from hashlib import sha256
import json
from math import gcd
from check_pair import check
from lift import project,check as projection
from four import entries
import three_partner as tp

def group(x):
    n=len(x)
    c=sum(i*a for i,a in enumerate(x))%n
    z=x[c:]+x[:c]
    return [u for u in range(1,n)if gcd(u,n)==1 and
            all(z[u*i%n]==a for i,a in enumerate(z))]


def audit(example):
    x,r,h,v,signs=example
    report=check(signs)
    assert report['sums']==[1,1]and not report['accepted']
    # Independently count every directed difference of the two supports.
    counts=[0]*333
    for row in signs:
        negative=[i for i,z in enumerate(row)if z==-1]
        assert len(negative)==166
        for i in negative:
            for j in negative:counts[i-j]+=1
    assert [4*n-662 for n in counts]==report['correlations']
    assert any(gcd(s,333)==1 for s in report['failed_lags'])
    for d in (3,9,37,111):
        projection(*[project(w,d)for w in signs])
    A,B=[project(w,111)for w in signs]
    a,b=[project(w,37)for w in signs]
    data=entries(x)
    assert a==[data[-1]]+[data[(tp.CL[i]+r)%12]for i in range(1,37)]
    assert b==entries(v)
    assert all(A[10*i%111]==A[i] and
               3*B[10*i%111]-b[10*i%37]==3*B[i]-b[i%37] for i in range(111))
    assert any((B[10*i%111]-B[i])%3 for i in range(111))
    info=[[group(w)for w in u]for u in [signs,[A,B]]]
    assert info==[[[1,10,100],[1]]]*2
    return len(report['failed_lags'])


def verify(exceptions=None):
    if exceptions is None:exceptions=list(tp.exceptions(tp.read()))
    doc=(tp.E/'shifted-lifts.json').read_bytes()
    assert sha256(doc).hexdigest()=='adc44ccd57a999066d549d3bffd36557c78b793f52c4fa14d3cb20bbba6d6052'
    records=json.loads(doc)
    assert sorted(tuple(v[:4])for v in records)==sorted(exceptions)
    print('ten projected lifts, failed lag counts',[audit(v)for v in records])


if __name__=='__main__':verify()
