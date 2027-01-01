"""Recheck the later certificates and intersect them with the earlier full test.

Run from the repository with Python 3.11 or newer and assertions enabled.
The published table of 132 classes is kept unchanged.
"""
from collections import Counter
from math import gcd
import sys
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions.")
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'anc'))
import exception as E


def update():
    # Recreate and verify the original list, including the order-333 tests.
    before=E.run()
    data=E.archive(HERE/'more.json')
    base=E.archive(E.HERE/'order111.json.xz')
    certs=base['primes']+data['primes']
    assert len({c[0] for c in certs})==len(certs)
    primes=E.ec_proofs.proven(sorted(certs))
    classes=list(E.ninth.classes())
    margins=[tuple(m) for i,p,m,k,h in E.margins.prescribed_codes()]
    active={j for j,row in before}
    assert len(active)==13 and not active.intersection(r[0] for r in base['cases'])
    old_count=Counter(j for j,row in before)
    for j,entries,q,tag,*info in data['cases']:
        active.remove(j)
        i,v,count=classes[j]
        assert entries==list(map(list,v))
        x=[0]*111
        for a,z in v:
            x[a]=z
        t=E.U.target(x)
        assert gcd(666,q)==1 and q==E.R.mixed_norm(t)
        if tag=='order':
            d,=info
            assert d>1 and q%d==0 and gcd(d,q//d)==1 and d%111!=1
        else:
            assert tag in ('norm','symbol')
            if tag=='symbol':
                factors,fixed,parts,valid=info
                assert not fixed and not valid and 1<=len(factors)<=5
                assert all(p%111==1 and e==1 for p,e in factors)
            assert not E.R.certify(x,t,q,primes,E.R.margin_norm(margins[i]),[tag,*info])
        print("Removed",j,tag,old_count[j],"classes")
    # Intersect in the other order, by expanding every affected triple.
    catalog=E.placements()
    current={u for u,j in catalog.items() if j in active}
    for j,row,p,poly in E.archive(E.HERE/'order333.json.xz'):
        if j in active:
            u=tuple(zip(row[::2],row[1::2]))
            assert E.orbit(u)<=current
            current.difference_update(E.orbit(u))
    left=[row for row in before if row[0] in active]
    expand=[E.orbit(tuple(zip(row[::2],row[1::2]))) for _,row in left]
    assert len(current)==3*len(left) and set().union(*expand)==current
    assert len(left)==data['left']
    print("Unexcluded",len(left),"classes,",len(current),"placements",sorted(active))
    return left


if __name__=='__main__':
    out=update()
    if sys.argv[1:]==['--list']:
        print(json.dumps(out))
    else:
        assert not sys.argv[1:]
