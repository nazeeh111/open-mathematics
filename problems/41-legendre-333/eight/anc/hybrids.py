"""Verify the hybrid words and the unsigned disagreement patterns.

The table of fourteen possible column patterns is checked independently by
census.py. This file takes that table as input. Positions numbered 0..3
in the list p carry the positive discrepancies. Positions 4..7 carry the
negative discrepancies. Every replacement labels the eight occurrences
separately, including distinct occurrences in a single column.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import json,math
import margins

if not __debug__:raise RuntimeError('Enable assertions.')


def shape(p):
    images={tuple(sorted((u*j+l)%37 for j in p))
            for u in range(1,37)for l in range(37)}
    assert len(images)==1332
    return min(images)


def test_tables(p,m):
    by_word={}
    for r in range(256):
        a=list(m)
        for j,q in enumerate(p):a[q]+=1 if r>>j&1 else -1
        assert all(t%2 and abs(t)<=9 for t in a)
        by_word.setdefault(tuple(a),[]).append(r)
    assert len(by_word)=={1:256,2:192,3:128}[p.count(0)]
    by_corr={}
    by_image={}
    for a,L in by_word.items():
        assert a!=(a[0],)*37
        assert all(any(a[t]!=a[(s-t)%37] for t in range(37))for s in range(37))
        c=tuple(margins.ac(a))
        assert c not in by_corr
        by_corr[c]=L
        for h in range(1,19):
            image=tuple(c[h*t%37] for t in range(37))
            assert image not in by_image
            by_image[image]=(c,h)
    # All ordered pairs of records, including repeated records. Sums
    # need not be prescribed here. The target forces both to be signs.
    targets=set()
    for v,(c,h)in by_image.items():
        w=tuple(668*(s==0)-18-i for s,i in enumerate(v))
        for i,j in product(by_corr[c],by_corr.get(w,())):
            targets.add((i,j,h))
    assert targets=={(15,240,1),(240,15,1)}
    return len(by_word)


def reduce_equations(rows,n):
    B=[list(row) for row in rows]
    piv=[]
    for k in range(n):
        r=len(piv)
        j=next((i for i in range(r,len(B))if B[i][k]%3),None)
        if j is None:continue
        B[j],B[r]=B[r],B[j]
        B[r]=[x*B[r][k]%3 for x in B[r]]
        for j in range(len(B)):
            if r!=j:B[j]=[(x-B[j][k]*y)%3 for x,y in zip(B[j],B[r])]
        piv.append(k)
    ker=[]
    for k in range(n):
        if k in piv:continue
        v=[0]*n;v[k]=1
        for i,p in enumerate(piv):v[p]=-B[i][k]%3
        assert all(sum(a*b for a,b in zip(v,h))%3==0 for h in rows)
        ker.append(v)
    return ker


def rows(p,m):
    n=[p[:4].count(j)-p[4:].count(j) for j in range(37)]
    P=sorted(set(p))
    h=len(P)
    def s(a,d):return [a[(i+d)%37]-a[(i-d)%37]for i in P]
    matrix=[s(m,d)+s(n,d) for d in range(1,19)]
    ker=reduce_equations(matrix,2*h)
    assert len(ker) in (1,2)
    permitted=0
    for r in product(range(3),repeat=len(ker)):
        v=[sum(x*y for x,y in zip(r,z))%3 for z in zip(*ker)]
        # On singletons outside column zero the two entries vanish
        # simultaneously for a putative row reflection of a hybrid.
        if any(bool(v[j])!=bool(v[j+h]) for j,i in enumerate(P) if i!=0):continue
        permitted+=1
        assert all(sum(a*b for a,b in zip(v[h:],z[h:]))%3==0 for z in matrix)
    return len(ker),permitted


def recover(sites):
    # A necessary test. Returning data does not assert a solution.
    assert len(sites)==8 and len(set(sites))==8
    assert all(type(j) is int and 0<=j<333 for j in sites)
    data=json.loads(Path(__file__).resolve().with_name('pairs.json').read_bytes())
    labels=tuple(sorted(i%37 for i in sites))
    matches=[]
    for i,(p,m,_,_) in enumerate(data):
        for u in range(1,37):
            for c in range(37):
                if tuple(sorted((u*j+c)%37 for j in p))!=labels:continue
                cols={(u*j+c)%37 for j in p[:4]}
                x=[0]*333
                for j in sites:x[j]=1 if j%37 in cols else -1
                sums=[0]*37
                for j,v in enumerate(m):sums[(u*j+c)%37]=v
                target=[334*(d==0)-1-t for d,t in enumerate(margins.ac(x))]
                matches.append((i,x,sums,target))
    assert len(matches)<=1
    return matches[0]if matches else None


def verify():
    seen=set()
    nwords=0
    stats=Counter()
    for i,p,m,_,_ in margins.prescribed_codes():
        key=shape(p)
        assert key not in seen
        seen.add(key)
        nwords+=test_tables(p,m)
        stats[rows(p,m)]+=1
        # Synthetic inputs to the reconstruction, including a repeated
        # column. No choice of agreement signs is being asserted.
        q=[(41*j+5)%37 for j in p]
        sites=[c+37*q[:j].count(c)for j,c in enumerate(q)]
        j,x,y,r=recover(sites)
        assert j==i and [x[t]for t in sites]==[1]*4+[-1]*4
        assert all(y[(41*c+5)%37]==m[c] for c in range(37))
        assert r[0]==325 and sum(r)==1
    assert nwords==2944
    assert recover(list(range(8))) is None
    print('Unsigned patterns',len(seen),'column words',nwords)
    print('Kernel dimension and allowed vectors',dict(stats))
    units=sum(math.gcd(i,333)==1 for i in range(333))
    assert units==216
    assert 2*units*333*256==36827136
    assert 126*units*333==9062928
    print('Affine images with signs',36827136,'normalized images',9062928)


if __name__=='__main__':verify()
