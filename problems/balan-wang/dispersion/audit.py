"""Independent audit of the saved simultaneous lists.

For these small examples enumerate all maximal minors by exterior products.
Use a rational arithmetic mean and a separate rational upper estimate for
the weighted geometric mean. No field search or primary verifier is imported.
"""
from pathlib import Path
from math import comb, prod
from fractions import Fraction as F
from collections import defaultdict
import argparse
import csv
import json

HERE = Path(__file__).resolve().parent


def check(p, message):
    if not p:
        raise ValueError(message)


def exterior(a):
    n,m = len(a),len(a[0])
    t = {0:1}
    for row in zip(*a,strict=True):
        nxt = defaultdict(int)
        for old,z in t.items():
            for i,b in enumerate(row):
                if old & (1<<i):
                    continue
                sign = 1 if (old>>(i+1)).bit_count()%2==0 else -1
                nxt[old|(1<<i)] += z*b*sign
        t = nxt
    check(len(t)==comb(n,m) and all(t.values()),"full spark")
    return {b:v*v for b,v in t.items()}


def log_upper(x):
    """Upper bound log_2(x) by integer bisection of the fractional powers.

    Shift the binary exponent away first. The binary digits are generated
    by squaring an outward rounded dyadic mantissa. The accumulated error
    can only increase the log estimate.
    """
    a,b = x.numerator,x.denominator
    check(a>0,"positive argument")
    j = a.bit_length()-b.bit_length()
    y = x/F(2)**j
    if y<1:
        j -= 1
        y *= 2
    if y==1:
        return F(j)
    unit = 1<<176
    z = -(-(y.numerator*unit)//y.denominator)
    if z>=2*unit:
        return F(j+1)
    v = 0
    for r in range(100):
        # z/2^176 upper bounds a mantissa between 1 and 2. If
        # it is at the endpoint, round up the remaining fraction.
        if z==2*unit:
            return j+F(v+1,1<<r)
        check(unit<=z<2*unit,"dyadic interval")
        w = z*z
        bit = int(w>=2*unit*unit)
        v = 2*v+bit
        z = -(-w//(unit<<bit))
    return j+F(v+1,1<<100)


def audit_one(record,table,n,m,bits,count):
    check(record["format"]=="uniform-volume-1","format")
    items = record["contacts"]
    check(1<=len(items)<=n,"length")
    w = items[0]["weights"]
    check(len(w)==n and all(type(t) is int and t>0 for t in w),"weights")
    check(all(r["weights"]==w for r in items),"one common field in benchmark")
    weighted = {b:d*prod(v for i,v in enumerate(w) if b & (1<<i))
                for b,d in table.items()}
    tot = sum(weighted.values())
    spent = [0]*n
    den = 0
    budget = F(0)
    listed = set()
    for t in items:
        b = t["block"]
        check(len(b)==m and b==sorted(set(b)) and
              all(type(j) is int and 0<=j<n for j in b),"distinct labels")
        key = sum(1<<j for j in b)
        check(key not in listed,"repeated block")
        listed.add(key)
        c = t["mass"]
        check(type(c) is int and c>0,"mass")
        den += c
        for j in b:
            spent[j] += c
        budget += c*log_upper(F(len(weighted)*weighted[key],tot))
    for i,s in enumerate(spent):
        check(s*tot==den*sum(d for b,d in weighted.items() if b & (1<<i)),
              "exact marginal")
    check(len(listed)==count and 0<bits<=-budget/den,"simultaneous geometric bound")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--table",type=Path,default=HERE/"bounds.csv")
    args = ap.parse_args()
    with args.table.open() as f:
        rows = list(csv.DictReader(f))
    names = sorted(p.stem for p in (HERE.parent/"orbits/unit").glob("*.json"))
    check(names and sorted(r["name"] for r in rows)==names,"coverage")
    total,contacts = 0,0
    for r in rows:
        a = json.loads((HERE.parent/"orbits/unit"/(r["name"]+".json")).read_text())["rows"]
        n,m = len(a),len(a[0])
        d = exterior(a)
        check(len(d)==int(r["blocks"]),"population")
        total += len(d)
        for mode in ("direct","fitted"):
            f = HERE/"records"/(r["name"]+"-"+mode+".json")
            x = json.loads(f.read_text())
            audit_one(x,d,n,m,F(r[mode+"_lower_bits"]),int(r[mode+"_size"]))
            contacts += len(x["contacts"])
        print("verified",r["name"],flush=True)
    print(len(rows),"designs,",total,"blocks,",contacts,"contacts across both lists")


if __name__=="__main__":
    main()
