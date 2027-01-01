"""Exact six-position colour calculation for five.md.

The first three a labels are distinct, so can be named 0,1,2 in order.
The terms near and far refer to strict distance comparisons at x.
"""
import json
from itertools import product


def obstruction(a,b):
    for k in range(6):
        # Dot product of the inward test normal e_k with the tangent
        # (-1)^j J e_j. The j=k arm bends to the far side.
        near={b[j] for j in range(6) if ((k-j)*(-1)**j)%6 in (1,2)}
        far={b[j] for j in range(6) if ((k-j)*(-1)**j)%6 in (0,4,5)}
        if (near & far) - {a[k],b[k]}:
            return True
        if a[(k+(-1)**k)%6] in near or a[(k-(-1)**k)%6] in far:
            return True
    return False


def check():
    total=0
    survivors=[]
    colours=set(range(5))
    for tail in product(range(5),repeat=3):
        a=(0,1,2)+tail
        if any(a[k] in (a[k-1],a[k-2]) for k in range(6)):
            continue
        choices=[sorted(colours-{a[k-1],a[k],a[(k+1)%6]}) for k in range(6)]
        for b in product(*choices):
            total+=1
            if not obstruction(a,b):
                if len(set(b))!=1:
                    raise ArithmeticError((a,b))
                survivors.append(["".join(map(str,w)) for w in (a,b)])
    if (total,len(survivors))!=(832,8):
        raise ArithmeticError("unexpected case count")
    return dict(candidates=total,survivors=survivors)


if __name__=="__main__":
    print(json.dumps(check(),indent=2))
