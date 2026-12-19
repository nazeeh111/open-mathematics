"""Proof records for the real cubic subfield of conductor nine."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
from cubic_arithmetic import choices
from cubic_symbols import Symbols, distribution, weak, period
from cubic_jacobi import check_periods
from cubic_ninth import ray, test9

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

E=Path(__file__).resolve().parents[1]/'evidence'
BOOK='af6cef3467e626c57a6135bd0f9d6729fab24e04bc0ad27d9c69051947fa2419'


def split_prime(S,row,tests):
    # Ignore the fixed exponents at all other primes. A coset of
    # Gal(K/Q(eta+eta^-1)) carries the orientation at this one.
    ((p,e),)=weak(row,10)
    assert p%333==1 and e==1 and row.g==9
    good=set()
    for k,s in tests:
        assert S.residue(p,10,k,s)[0]!=1
        good.add(k)
    assert {0,1}<=good
    check_periods((0,1),0,False,False)
    odd=tuple(sorted(good-{0,1}))
    assert odd
    check_periods(odd,0,False,True)


def force(S,row,target,tests):
    P=S.blocks(row,target)
    Q=S.equations(row,target,P,tests)
    a,b,extra=distribution(P,Q)
    assert a==b and not extra
    return a


def case(S,row,gen,route):
    how,first,second=route
    if first and first[0]=='split':
        split_prime(S,row,first[1])
    else:force(S,row,10,first)
    v=row.enlarge(10)
    if how=='short':
        assert not v.possibilities()
        return
    if how in ('impossible','force9'):
        result=ray(v,gen)
        if how=='impossible':
            assert result=='impossible'
            return
        assert result=='nine'
    elif how=='exact':assert 46 in v.G
    else:
        assert how=='char46'
        force(S,v,46,second)
    return test9(v)


def verify():
    src=(E/'pure-nine.json').read_bytes()
    assert sha256(src).hexdigest()==BOOK
    data=json.loads(src)
    S=Symbols(data)
    a={(p,u):z for p,u,z in data['ninth']}
    assert len(a)==len(data['ninth'])
    def gen(p,u):return a[p,u]
    stats,rows=choices(9)
    assert stats==dict(input=70015,valuations=52087,groups=29239,short=5494,kept=1235)
    counts=Counter()
    for pair,(j,*route)in zip(rows,data['rows'],strict=True):
        assert j in (0,1)
        res=case(S,pair[j],gen,route)
        if res:assert all(not w[-1] for w in res)
        counts[route[0]]+=1
    # Extra check of *all* exceptional order-nine parameter sets,
    # including the positive control rejected through the other row.
    runs=[]
    for i,pair in enumerate(rows):
        for j,v in enumerate(pair):
            for record in test9(v.enlarge(10)):
                runs.append([i,j,*record])
    assert runs==data['nine'] and len(runs)==8
    assert sum(r[-1]for r in runs)==4
    assert all(data['rows'][i][0]!=j for i,j,*q in runs if q[-1])
    print('Primitive powers in the field of conductor nine',dict(counts))
