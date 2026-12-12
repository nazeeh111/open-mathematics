"""Verify a proper-divisor witness. Exit success is restricted to that claim."""
from pathlib import Path
from math import gcd
import json
import sys


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def check(rows):
    require(type(rows) is list and len(rows)==2, "wrong arity")
    for x in rows:
        require(type(x) is list and len(x)==333, "length")
        require(all(type(t) is int and abs(t)==1 for t in x) and sum(x)==1, "signs or mass")
    # Independent multiplier test, allowing a separate translation of each row.
    groups=[]
    for x in rows:
        c=sum(i*s for i,s in enumerate(x))%333
        z=x[c:]+x[:c]
        groups.append([k for k in range(1,333) if gcd(k,333)==1 and
                       all(z[k*j%333]==z[j] for j in range(333))])
    common=sorted(set(groups[0])&set(groups[1]))
    # Compute intersections on negative supports, without a convolution routine.
    p=[0]*333
    for x in rows:
        support=[i for i,t in enumerate(x) if t==-1]
        for i in support:
            for j in support:
                p[(i-j)%333]+=1
    d=[4*k-662 for k in p]
    require(d[0]==666, "diagonal")
    errors=[k for k in range(1,333) if d[k]!=-2]
    require(all(gcd(k,333)==1 for k in errors), "nonunit residual")
    for m in [1,3,9,37,111]:
        projected=[sum(d[i::m]) for i in range(m)]
        require(projected==[668-666//m]+[-666//m]*(m-1), "bad projection")
    return dict(groups=groups, common=common, nonunit_lags=116,
                bad_unit_lags=len(errors), correlations=d,
                energy=sum(((k+2)//4)**2 for k in d[1:167]), full_solution=not errors)


if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("usage: python3 check_partial.py pair.json")
    print(json.dumps(check(json.loads(Path(sys.argv[1]).read_text()))))
