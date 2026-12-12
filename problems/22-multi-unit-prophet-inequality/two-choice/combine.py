"""Validate independent block outputs and locate the tightest separation.

Run each block with search before using this cross-check. The log table alone
is not a proof. The C++ checker accepts each pair of original witnesses.
"""
from pathlib import Path
import hashlib

UNIT = 1<<61
def join(files,first,last,partial=False):
    rows={}
    for path in files:
        data=path.read_text().splitlines()
        prev=None
        for row in data:
            n,lo,hi=map(int,row.split())
            if not (first<=n<=last and 0<lo<=hi<UNIT):
                raise ValueError((path,row))
            if prev is not None and n!=prev+1:
                raise ValueError((path,n,prev))
            prev=n
            if n in rows:
                a,b=rows[n]
                if hi<a or lo>b:raise ValueError((n,"incompatible certificates"))
                lo,hi=max(a,lo),min(b,hi)
            rows[n]=lo,hi
    missing=sorted(set(range(first,last+1))-rows.keys())
    if missing and not partial:
        raise ArithmeticError(f"{len(missing)} horizons missing, starting at {missing[0]}")
    gaps=[(rows[n][0]-rows[n+1][1],n) for n in rows if n+1 in rows]
    small=min(gaps)
    scaled=min((g*(n+1)**2,n) for g,n in gaps)
    if small[0]<=0:raise ArithmeticError(small)
    if scaled[0]*1000<UNIT:raise ArithmeticError(("scaled",scaled))
    if 3 in rows and (UNIT-rows[3][1])*9000<UNIT:
        raise ArithmeticError("two draws")
    body=''.join(f'{n} {l} {u}\n' for n,(l,u) in sorted(rows.items()))
    print("Verified integer rows:",len(rows), "adjacent gaps:",len(gaps))
    print("Minimum gap",small[0],"at",small[1],"scale",UNIT)
    print("Minimum (n+1)^2 times gap",scaled[0],"at",scaled[1],"scale",UNIT)
    print("SHA256 of combined run:",hashlib.sha256(body.encode()).hexdigest())
    if missing:
        lo=last
        for k in range(last,first,-1):
            if k not in rows:break
            lo=k
        print("Uncovered:",len(missing),"smallest",missing[0],"largest",missing[-1],"tail from",lo)
    return body

if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--partial',action='store_true')
    p.add_argument('--write',type=Path)
    p.add_argument('files',type=Path,nargs='+')
    a=p.parse_args()
    result=join(a.files,3,14000,a.partial)
    if a.write:a.write.write_text(result)

