"""Independent exact verification for arrays of prescribed maximum minor.

Fast mode checks every row on a finite-field rational normal curve and
verifies the real determinant bound by Cramer's rule. --all also enumerates
all square row submatrices using only integer arithmetic.
"""
import argparse
from itertools import combinations
import json
from math import comb,isqrt,prod,gcd
from pathlib import Path


def check(ok,message):
    if not ok:
        raise ValueError(message)


def det(rows):
    """Fraction-free elimination with integer row swaps."""
    a = list(map(list,rows))
    last,sign = 1,1
    for j in range(len(a)-1):
        i = next((k for k in range(j,len(a)) if a[k][j]),None)
        if i is None:
            return 0
        if i!=j:
            a[i],a[j] = a[j],a[i]
            sign = -sign
        for k in range(j+1,len(a)):
            for s in range(j+1,len(a)):
                a[k][s],rem = divmod(a[k][s]*a[j][j]-a[k][j]*a[j][s],last)
                check(rem==0,"nonintegral elimination")
        last = a[j][j]
    return sign*a[-1][-1]


def coordinates(rows,x):
    return [det(rows[:j]+[x]+rows[j+1:]) for j in range(len(rows))]


def stats(a):
    """Also usable on any full-rank integer n by r matrix."""
    check(type(a) is list and a and type(a[0]) is list and len(a)>=len(a[0])>=2,"shape")
    r = len(a[0])
    check(all(type(v) is list and len(v)==r and all(type(x) is int for x in v) for v in a),
          "integer rows")
    count,height,common,low = 0,0,0,None
    for sub in combinations(a,r):
        d = abs(det(sub))
        check(d>0,"not full spark")
        count += 1
        common,height = gcd(common,d),max(height,d)
        low = min(low,d) if low is not None else d
    check(count==comb(len(a),r),"coverage")
    return count,low,height,common


def proportional(x,y,p):
    i = next((j for j,v in enumerate(y) if v%p),None)
    return i is not None and x[i]%p!=0 and all((u*y[i]-v*x[i])%p==0
                                               for u,v in zip(x,y,strict=True))


def verify(c,exhaustive=False):
    check(type(c) is dict and set(c)=={"format","rank","height","prime","base","rows"}
          and c["format"]=="full-spark-height-v1","format")
    p,r,h,q = (c[k] for k in ("prime","rank","height","base"))
    check(all(type(v) is int for v in (p,r,h,q)) and h>0 and q>=2 and p>r>=2,"parameters")
    check(all(p%j for j in range(2,isqrt(p)+1)) and h%p!=0,"prime")
    a = c["rows"]
    check(type(a) is list and len(a)==p+1 and all(type(row) is list and len(row)==r and
          all(type(v) is int for v in row) for row in a),"integer matrix")
    b = a[:r]
    check(det(b)==h,"maximum witness")
    check(all(b[i][j]==(q if j==i else -1 if j==i-1 else 0)
              for i in range(1,r) for j in range(r)),"base pattern")
    check(a[r]==[0]*(r-1)+[1],"extra anchor")
    den = coordinates(b,a[r])
    check(den[0]==1 and all(v%p for v in den),"unimodular witness or frame mod p")
    # v(0),...,v(r-1) form a basis over F_p. Compute all coordinates
    # anew by determinants, including infinity and the prescribed v(r).
    def point(t):
        return [pow(t,j,p) for j in range(r)] if t<p else a[r]
    basis = [point(t) for t in range(r)]
    check(det(basis)%p!=0,"modular basis")
    h0 = coordinates(basis,point(r))
    check(all(v%p for v in h0),"modular coordinates")
    peak = 0
    for t in range(r,p+1):
        x = coordinates(b,a[t])
        energy = sum(z*z for z in x)
        peak = max(peak,energy)
        check(energy<h*h,"too long in anchor coordinates")
        y = [(v*u*pow(z,-1,p))%p for v,u,z in zip(coordinates(basis,point(t)),den,h0,strict=True)]
        check(proportional(x,y,p),"off the prescribed projective curve")
    if exhaustive:
        check(stats(a)==(comb(p+1,r),1,h,1),"full enumeration")
    return peak


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file",type=Path)
    p.add_argument("--all",action="store_true",help="enumerate every maximal minor as well")
    x = p.parse_args()
    c = json.loads(x.file.read_text())
    peak = verify(c,x.all)
    n,r,h = len(c["rows"]),c["rank"],c["height"]
    print(f"Certified all {comb(n,r)} blocks. Minimum 1, maximum {h}, gcd 1.")
    print(f"Largest squared anchor norm on the remaining rows {peak}/{h*h}.")
