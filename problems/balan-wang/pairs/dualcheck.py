"""Independent check of the complementary pair table, with no optimizer imports.

On the small examples use all exterior coordinates. On the larger modular
examples use a characteristic polynomial and a two-label inclusion formula
on the original Gram matrix. Read the signal pairs directly.
"""
from fractions import Fraction as F
from math import comb,prod
from pathlib import Path
import csv
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"dispersion"))
from audit import exterior,check
from audit_large import characteristic,mul


def decode(name):
    return json.loads(name.read_text())


def small(a,w,k,bases):
    data = exterior(a)
    free = [i for i in range(len(a)) if i!=k]
    def mask(b):
        return sum(1<<i for i in b)
    v = [data[mask(b)] for b in bases]
    eligible = {t:x for t,x in data.items() if t & (1<<k)}
    full = (1<<len(a))-1
    products = [d*data[(full^u)|(1<<k)] for u,d in eligible.items()]
    check(min(products)==v[0]*v[1],"global minimum product for this shared label")
    values = {t:d*prod(w[i] for i in free if t & (1<<i)) for t,d in eligible.items()}
    sums = [sum(d for t,d in values.items() if t & (1<<i)) for i in free]
    return sum(values.values()),sums,v


def modular(a,w,k,bases):
    """Two-row coefficients from entries of the adjugate kernel."""
    n,m = len(a),len(a[0])
    p = {16:31,20:41,24:53}[m]
    check(n<=p and all(p%i for i in range(2,p)),"distinct residues")
    for i,r in enumerate(a):
        for t,x in enumerate(r):
            check(-p<2*x<p and (x-i**t)%p==0,"centered powers")
    tr = list(zip(*a,strict=True))
    g = mul(tr,[[x*u for x in r] for r,u in zip(a,w,strict=True)])
    d,adj = characteristic(g)
    h = mul(mul(a,adj),tr)
    check(d>0 and w[k]==1,"rank and shared gain")
    z = h[k][k]
    out = []
    for i in range(n):
        if i!=k:
            v,r = divmod(w[i]*(h[i][i]*z-h[i][k]*h[k][i]),d)
            check(r==0,"integral two-label weight")
            out.append(v)
    v = [characteristic([a[i] for i in sorted(b)])[0]**2 for b in bases]
    check(all(t%p!=0 for t in v),"Vandermonde")
    return z,out,v


def signal(a,file):
    data = decode(file)
    x,y = data["x"],data["y"]
    check(data["format"]=="critical-signals-v1" and
          all(type(t) is int for t in x+y) and len(x)==len(y)==len(a[0]),"signal length")
    def sq(x):
        return sum(t*t for t in x)
    diff = [u-v for u,v in zip(x,y,strict=True)]
    plus = [u+v for u,v in zip(x,y,strict=True)]
    distance = min(sq(diff),sq(plus))
    check(distance>0,"distinct signals")
    def reading(r,z):
        return sum(t*v for t,v in zip(r,z,strict=True))**2
    pieces = [F(min(reading(r,diff),reading(r,plus)),sq(r)) for r in a]
    check(sum(b>0 for b in pieces)==1,"one changed amplitude")
    return sum(pieces)/distance


def rounded(v,s,k,up):
    step = F(1,10**12)
    t = F(s)
    check(t>=0 and len(s.split('.')[-1])==12,"reported decimal")
    if up:
        check((t-step)**k<v<=t**k,"upper rounding")
    else:
        check(t**k<=v<(t+step)**k,"lower rounding")


def audit(row):
    name,mode = row["array"],row["search"]
    k = int(row["shared"])
    big = name.startswith("mod-")
    base = "dispersion/large" if big else "orbits/unit"
    data = decode(HERE.parent/base/(name+".json"))
    a = data["rows"]
    n,m = len(a),len(a[0])
    check(n==2*m-1 and all(len(r)==m and all(type(x) is int for x in r) for r in a),"array")
    check(int(row["partitions"])*2==comb(n-1,m-1),"partitions")
    f = f"{name}-{k}-{mode}.json"
    r = decode(HERE/"records"/f)
    check(set(r)=={"format","first","shared","exchange","weights"} and
          r["format"]=="critical-pair-v1" and r["shared"]==k and
          type(r["shared"]) is int and 0<=k<n,"format")
    b = set(r["first"])
    c = set(range(n))-b|{k}
    check(k in b and sorted(b)==r["first"] and len(b)==len(c)==m,"partition")
    i,j = r["exchange"]
    check(all(type(v) is int for v in r["first"]+[i,j]) and i in b-c and j in c-b,
          "exchanged labels")
    w = r["weights"]
    check(len(w)==n and all(type(t) is int and t>0 for t in w) and w[k]==1,"weights")
    z,counts,v = (modular if big else small)(a,w,k,[b,c,b-{i}|{j},c-{j}|{i}])
    check(all(0<x<z for x in counts) and sum(counts)==(m-1)*z,"inclusions")
    ell = z.bit_length()+48-int(z & (z-1)==0)
    # The sum of the positive entries of a zero-sum vector is half
    # of its l1 norm. This avoids selecting signs in the main checker.
    loss = F((n-2)*ell*sum(abs(z-2*u) for u in counts),4*z)
    check(0<=loss<1,"loss")
    ref = F(v[0]*v[1]*prod(w)*comb(n,m)**2,z**2)
    rounded(ref,row["geomean_lower"],4,False)
    rounded(ref*((1+F(1,2**48))/(1-loss))**2,row["geomean_upper"],4,True)
    ratio = F(v[0]*v[1],v[2]*v[3])
    sqscore = min(ratio,1/ratio)
    rounded(sqscore,row["exchange_upper"],4,True)
    direct = signal(a,HERE/"witness"/f)
    check(direct**2<=sqscore,"direct check no larger than swap")
    rounded(direct,row["unit_signal_upper"],2,True)
    return f


def main():
    with (HERE/"results.csv").open() as stream:
        rows = list(csv.DictReader(stream))
    allnames = {f.stem for f in (HERE.parent/"orbits/unit").glob("*.json")}
    expected = {(s,"0","exact",1) for s in allnames}
    expected.update((f"mod-{m}",str(i),t,128 if i==0 else 64)
                    for m,i in ((16,0),(20,0),(24,0),(24,1),(24,23))
                    for t in ("volume","omega"))
    found = {(d["array"],d["shared"],d["search"],int(d["starts"])) for d in rows}
    check(len(found)==len(rows) and found==expected,"table coverage")
    checked = set()
    for row in rows:
        f = audit(row)
        print("verified",f,flush=True)
        checked.add(f)
    for folder in ("records","witness"):
        check(checked=={p.name for p in (HERE/folder).glob("*.json")},"coverage")
    print("Verified",len(checked),"pair records and the same number of signal records.")


if __name__=="__main__":
    main()
