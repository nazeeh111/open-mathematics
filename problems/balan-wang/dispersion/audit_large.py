"""An independent integer calculation for the large simultaneous lists.

Recover determinants and Gram adjugates from the characteristic polynomial.
Check the full adjugate identity, inclusion masses and a second log bound.
Reads no code from the list construction or its primary checker.
"""
from fractions import Fraction as F
from pathlib import Path
from math import comb, prod
import json

from audit import log_upper, check


HERE = Path(__file__).resolve().parent


def mul(a,b):
    right = list(zip(*b,strict=True))
    return [[sum(u*v for u,v in zip(row,col,strict=True)) for col in right] for row in a]


def characteristic(a):
    """Return det(a) and adj(a) by the Faddeev-LeVerrier recursion."""
    n = len(a)
    b = [[int(i==j) for j in range(n)] for i in range(n)]
    for k in range(1,n+1):
        c = mul(a,b)
        v,rest = divmod(sum(c[i][i] for i in range(n)),k)
        check(not rest,"integral coefficient")
        if k==n:
            sign = (-1)**(n-1)
            check(all(c[i][j]==v*int(i==j) for i in range(n) for j in range(n)),
                  "last characteristic coefficient")
            return sign*v,[[sign*x for x in row] for row in b]
        for i in range(n):
            c[i][i] -= v
        b = c


def case(m,p):
    n = 2*m-1
    a = json.loads((HERE/"large"/f"mod-{m}.json").read_text())["rows"]
    check(len(a)==n and all(len(r)==m for r in a),"shape")
    check(p>=n and p>1 and all(p%k!=0 for k in range(2,p)),"distinct labels in field")
    for i,r in enumerate(a):
        z = 1
        for t in r:
            check(type(t) is int and -p<2*t<p and (t-z)%p==0,"power residue")
            z *= i
    # All maximal minors are nonzero modulo p by Vandermonde's identity.
    record = json.loads((HERE/"large"/f"list-{m}.json").read_text())
    contacts = record["contacts"]
    check(record["format"]=="uniform-volume-1" and 0<len(contacts)<=n,"list")
    w = contacts[0]["weights"]
    check(len(w)==n and all(type(x) is int and x>0 for x in w),"weights")
    lengths = {q*sum(x*x for x in r) for r,q in zip(a,w,strict=True)}
    check(len(lengths)==1,"equalized lengths")
    gram = mul(list(zip(*a,strict=True)),[[x*v for x in r] for r,v in zip(a,w,strict=True)])
    z,adj = characteristic(gram)
    check(z>0,"Gram volume")
    freq = [0]*n
    total = 0
    cost = F(0)
    unique = set()
    for c in contacts:
        b = c["block"]
        check(len(b)==m and b==sorted(set(b)) and
              all(type(i) is int and 0<=i<n for i in b),"block")
        unique.add(tuple(b))
        d,_ = characteristic([a[i] for i in b])
        count = c["mass"]
        check(type(count) is int and count>0 and c["weights"]==w and d%p,"mass and volume")
        for i in b:
            freq[i] += count
        total += count
        val = F(comb(n,m)*d*d*prod(w[i] for i in b),z)
        cost += count*log_upper(val)
    check(len(unique)==len(contacts),"distinct blocks")
    for q,r,h,f in zip(w,a,mul(a,adj),freq,strict=True):
        check(z*f==total*q*sum(u*v for u,v in zip(r,h,strict=True)),"inclusion")
    return len(unique),-cost/total


def main():
    for m,p in ((16,31),(20,41),(24,53)):
        size,bits = case(m,p)
        check(bits>0,"strict decrease")
        print("audited",m,"listed",size,"bits * 10^9 >=",bits*10**9//1,flush=True)


if __name__=="__main__":
    main()
