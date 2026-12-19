"""The pure cubic field of conductor 37 at a primitive 333rd root."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
from pathlib import Path
import json

import cubic_trace as trace
from cubic_symbols import (Symbols, distribution, weak, subgroup, explicit,
                           period, RULES, auxiliary)
from cubic_arithmetic import (choices, decomposition, factors, U, N, stable)
from cubic_ninth import vector, eval_eta

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

E=Path(__file__).resolve().parents[1]/'evidence'
BOOK='8846718d1435b9796f523063df484070f958755add89e3a8cf2b113050a99a67'


def ray199(row,S,tests):
    # The 199 component is invisible to the two characters retained
    # here. First check that they force the desired symmetry at 2357.
    assert row.q==199*2357 and 10 in row.G and row.L==60
    groups=S.blocks(row,112)
    eq=S.equations(row,112,groups,tests)
    indices=[i for i,t in enumerate(groups)if t[0]==2357]
    assert len(indices)==2 and len(groups)==3
    assert all(c[k]==(1,1,1) for q,c in eq for k in range(3)if k not in indices)
    rows=[groups[k]for k in indices]
    small=[(q,[c[k]for k in indices])for q,c in eq]
    assert distribution(rows,small)==(4,4,[])

    # The full set of choices of one of each pair of primes over 199
    # in Q(eta) is represented by two Jacobi sums and their conjugates.
    p=199
    exp={pow(3,i,p):i%9 for i in range(p-1)}
    assert len(exp)==198
    orientations=set()
    passed=set()
    allowed={tuple(pow(eval_eta(vector(w),u,37),12,37) for u in (16,16**2,16**4))
             for w,c in row.possibilities()}
    assert len(allowed)==2
    eta=pow(3,22,p)
    labels=(1,2,4,8,7,5)
    for k in (1,3):
        a=[0]*9
        for j in range(2,p):a[k*(exp[j]+exp[(1-j)%p])%9]+=1
        val=[sum(x*a[j-h] for j,x in enumerate(a))-p*(h==0)for h in range(9)]
        assert all(val[i]==val[i+3]for i in range(6))
        for v in labels:
            zero=tuple(int(eval_eta(a,pow(eta,v*l,p),p)==0) for l in labels)
            assert all(zero[i]+zero[i+3]==1 for i in range(3))
            orientations.add(zero)
            for e,z in product(range(9),(-1,1)):
                check=tuple(z*pow(u,e,37)*2357**2*pow(eval_eta(a,pow(u,v,37),37),4,37)%37
                            for u in (16,16**2,16**4))
                if check in allowed:
                    assert all(zero[i]==zero[(i+2)%6]for i in range(6))
                    passed.add(zero)
    assert len(orientations)==8 and len(passed)==2
    assert subgroup(199,10)==frozenset(u for u in stable(37)if u%9==1)


def ramified(row):
    # In this branch the remaining prime is 37. The values at z=1
    # determine exactly which of the two valuations is zero.
    assert 10 in row.G and row.g==37
    if row.q%37:return
    assert row.L==148 and row.h==(0,0)
    for w,c in row.possibilities():
        assert w[1:]==((0,0),(0,0)) and w[0] in ((-14,-6),(-8,6))
        v=vector(w)
        for j in (1,2,4):
            p,q=(eval_eta(v,pow(16,r*j,37),37)for r in (1,-1))
            assert (p==0)!=(q==0)
            assert p==eval_eta(v,pow(16,4*j,37),37)


def put(table,p,h,e,x):
    for u in subgroup(p,10):
        t=h*u%333
        assert (p,t) not in table and (p,333-t) not in table
        table[p,t]=x
        table[p,333-t]=e-x


def combine(S,row,parts,extra,tests):
    # Orbits not seen in the 10 equations are free variables in the
    # 112 equations. On a three-element orbit use the sum of the
    # three unknown valuations. Multiply the second test by 3.
    assert row.q%37 and extra
    left={p for p,h,e in parts}
    right={p for p,n in weak(row,112)}
    for p,e in factors(row.q):
        if p not in left|right:
            D=decomposition(p,333)
            assert 332 in D or 10 in D and 112 in D
    tail=[(p,h*112**i%333,e) for p,h,e in S.blocks(row,112)
          if p not in left for i in range(3)]
    primes=[auxiliary(RULES[112,k][4],s)[0]for k,s in tests]
    assert all(row.q%p for p in primes)
    def entries(group):
        result=[]
        for p,h,e in group:
            result.append(tuple(S.entry(p,h,112,k,s)if p in right else 1 for k,s in tests))
        return result
    def image(columns,exponents):
        z=[1]*len(tests)
        for v,e in zip(columns,exponents,strict=True):
            for i,x in enumerate(v):z[i]=z[i]*pow(x,e,primes[i])%primes[i]
        return tuple(z)
    first,last=entries(parts),entries(tail)
    lookup=defaultdict(list)
    for b in product(*(range(e+1)for p,h,e in tail)):
        key=image(last,[3*(e-2*t)for (p,h,e),t in zip(tail,b)])
        lookup[key].append(b)
    for digits in extra:
        for a in explicit(digits):
            key=image(first,[2*sum(v)-3*e for (p,h,e),v in zip(parts,a)])
            for b in lookup.get(key,()):
                table={}
                for (p,h,e),v in zip(parts,a):
                    for i,x in enumerate(v):put(table,p,h*10**i%333,e,x)
                for (p,h,e),x in zip(tail,b):put(table,p,h,e,x)
                yield table


def center_test(row):
    # The nontrivial nine-action fixes one of the three fibers.
    # Centering also makes the reflection pure on the other axis.
    assert 73 in row.G and (121 in row.G or 211 in row.G)
    assert row.M%6==1 and row.h==(0,0) and row.L<=151
    assert all(N((x,y))!=row.L for x,y in product(range(-14,15),repeat=2)
               if (x-1)%6==y%6==0)


def check_extra(row,table):
    def invariant(u):
        return all(table.get((p,u*h%333))==v for (p,h),v in table.items())
    if invariant(112):return
    assert invariant(211)
    if row.h!=(0,0):return
    if 73 in row.G:
        return center_test(row.enlarge(211))
    assert row.q in (147533,569473)
    for p,e in factors(row.q):
        assert e==1 and p%333 in stable(37)
        assert sum(l==p for l,u in table)==72
    return trace.least([key for key,x in table.items()if x])


def case(S,row,mode,test10,test112,certs):
    if mode=='center':
        assert not (test10 or test112 or certs)
        return center_test(row)
    parts=S.blocks(row,10)
    eq=S.equations(row,10,parts,test10)
    total,count,extra=distribution(parts,eq)
    v=row.enlarge(10)
    if mode=='short':
        assert not v.possibilities()
    elif mode=='ray':
        ray199(v,S,test112)
    else:
        assert mode=='ordinary'
        # Only this branch assumes 10. The other choices are handled
        # from their original labels in combine.
        assert 10 in v.G
        points=S.blocks(v,112)
        second=S.equations(v,112,points,test112)
        assert not distribution(points,second)[2]
        ramified(v)
    if not extra:
        assert not certs
        return
    pending=set()
    num=0
    for table in combine(S,row,parts,extra,test112):
        num+=1
        key=check_extra(row,table)
        if key:pending.add(key)
    nodes=trace.verify(S,row,pending,certs)
    return [count-total,num,nodes]


def verify():
    raw=(E/'pure-37.json').read_bytes()
    assert sha256(raw).hexdigest()==BOOK
    data=json.loads(raw)
    S=Symbols(data)
    stats,pairs=choices(37)
    assert stats==dict(input=8790,valuations=3573,groups=3305,short=740,kept=330)
    totals=Counter()
    for i,(rows,info)in enumerate(zip(pairs,data['rows'],strict=True)):
        j,mode,first,second=info
        assert j in (0,1)
        q=rows[j].q
        certs=data['trace'].get(str(q),[])
        res=case(S,rows[j],mode,first,second,certs)
        if res:print('Additional valuations',i,j,res)
        totals[mode]+=1
    print('Cubic field of conductor 37',dict(totals))
