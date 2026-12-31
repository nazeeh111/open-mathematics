"""Independent audit of the volume optima and both score comparisons.

Only the Python standard library is needed. The audit does not import the
search or the primary checker. It uses exterior products for determinants,
then counts overlaps instead of testing positive definite Gram matrices.
"""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
from math import comb, prod
from collections import defaultdict
import argparse
import csv
import json

HERE = Path(__file__).resolve().parent


def check(test, why):
    if not test:
        raise ValueError(why)


def integer_list(x, n):
    return type(x) is list and len(x)==n and all(type(t) is int for t in x)


def volumes(rows):
    n,m = len(rows),len(rows[0])
    check(n>m>=2 and all(integer_list(r,m) for r in rows),"integer matrix")
    level = {0:1}
    for j in range(m):
        new = defaultdict(int)
        for key,d in level.items():
            for k,row in enumerate(rows):
                bit = 1 << k
                if not key & bit:
                    sign = (-1)**(key>>(k+1)).bit_count()
                    new[key|bit] += sign*d*row[j]
        level = new
    check(len(level)==comb(n,m) and all(level.values()),"full spark")
    return {k:d*d for k,d in level.items()}


def bits(s):
    return sum(1<<i for i in s)


def profile(whole, w, n):
    check(integer_list(w,n) and min(w)>0,"weights")
    d = defaultdict(int)
    for b,value in whole.items():
        value *= prod(t for i,t in enumerate(w) if b & (1<<i))
        c = b
        while True:
            d[c] += value
            if not c:
                break
            c = (c-1)&b
    return d


def elementary(d, b, m):
    # e_j of the compressed projection is the sum of all inclusion
    # probabilities of j-sets contained in b. Keep the denominator d[0].
    e = [0]*(m+1)
    s = b
    while s:
        e[s.bit_count()] += d[s]
        s = (s-1)&b
    e[0] = d[0]
    return e


def shifted_positive(e, t):
    # The roots of det(z I + Q_b^T Q_b - t² I) are real.
    # Strict positivity of every coefficient is equivalent to negative roots.
    m = len(e)-1
    a,d = -t.numerator**2,t.denominator**2
    for i in range(m+1):
        if sum(comb(m-j,m-i)*e[j]*a**(i-j)*d**j for j in range(i+1))<=0:
            return False
    return True


def score(p, whole, m, lo, hi):
    check(0<lo<hi<=1 and hi-lo==Q(1,10**12),"score endpoints")
    found = False
    for b in whole:
        e = elementary(p,b,m)
        check(shifted_positive(e,lo),"lower bound")
        if not found and not shifted_positive(e,hi):
            found = True
    check(found,"upper witness")


def audit(row):
    def read(path):
        return json.loads((HERE/path/(row["design"]+".json")).read_text())
    def val(key):
        return Q(row[key])
    for name in ("prob_floor","prob_ceil","s_floor","s_ceil","all_s_ceil",
                 "all_t_ceil","alt_prob_ceil","alt_s_floor","alt_s_ceil","alt_t_floor"):
        check(0 < val(name) <= 1, "positive probability or score endpoint")
    check(min(val("gain_s_floor"),val("gain_t_floor"))>0, "positive ratio")
    check(0 <= int(row["accuracy_bits"]) <= 120, "reported accuracy")
    cert = read("records")
    a = read("../orbits/unit")["rows"]
    alt = read("../orbits/scale")
    check(cert["rows"]==alt["rows"]==a,"identical origins")
    n,m = len(a),len(a[0])
    whole = volumes(a)
    check(len(whole)==int(row["blocks"]),"count")
    p,r = (profile(whole,rec["weights"],n) for rec in [cert,alt])
    low = Q(min(p[b] for b in whole),p[0])
    other = Q(min(r[b] for b in whole),r[0])
    terms = cert["dual"]
    check(len(terms)==int(row["dual_size"])>0,"dual length")
    d = [0]*n
    w = z = 0
    used = set()
    for b,c in terms:
        check(integer_list(b,m) and b==sorted(set(b)) and bits(b) in whole
              and bits(b) not in used and type(c) is int and c>0,"active labels")
        used.add(bits(b))
        for j in b:
            d[j] += c
        w += c
        z += c*p[bits(b)]
    # Retain as much of the dual as possible. Both incidence and
    # nonincidence totals must remain below those of the design.
    keep = min([Q(1)]+[Q(t*w,p[0]*s) for i in range(n)
                for t,s in [(p[1<<i],d[i]),(p[0]-p[1<<i],w-d[i])] if s])
    u = Q(z,p[0]*w)
    l = u.denominator.bit_length()-u.numerator.bit_length()+1
    check(0<keep<=1 and u*(1<<l)>=1,"correction")
    divisor = 1-(1-keep)*l
    entropy = min(Q(1),u/divisor) if divisor>0 else Q(1)
    upper = min(entropy,Q(1,len(whole)))
    check(0<val("prob_floor")<=low<=upper<=val("prob_ceil"),"optimal probability")
    check(other<=val("alt_prob_ceil"),"other probability")
    check((1-low/upper)*(1<<int(row["accuracy_bits"]))<=1,"accuracy")
    score(p,whole,m,val("s_floor"),val("s_ceil"))
    score(r,whole,m,val("alt_s_floor"),val("alt_s_ceil"))
    err2 = 1-low/entropy
    slack = val("all_s_ceil")-val("s_ceil")
    check(val("all_s_ceil")==1 or (slack>=0 and slack**2>=err2),"all Parseval")
    # Recover the exact internal rounding at 16 decimals by checking
    # upper and lower rational comparisons for each squared candidate.
    def sqrt_up(x):
        l,h = -1,10**16
        while h-l>1:
            mid = (h+l)//2
            if Q(mid,10**16)**2 >= x:
                h=mid
            else:
                l=mid
        return Q(h,10**16)
    err = sqrt_up(err2)
    cap2 = Q(max(p[1<<i] for i in range(n)),p[0])
    cap = sqrt_up(cap2)
    if cap**2>cap2:
        cap -= Q(1,10**16)
    denom = max(cap-err, Q(0))
    check(val("all_t_ceil")==1 or denom and (val("s_ceil")+err)<=val("all_t_ceil")*denom
          or (val("s_ceil")+err)**2 <= val("all_t_ceil")**2*Q(m,n),"all cap")
    altcap2 = Q(max(r[1<<i] for i in range(n)),r[0])
    altlo = val("alt_s_floor")/sqrt_up(altcap2)
    check(altlo>=val("alt_t_floor"),"alternative at cap")
    check(val("gain_t_floor")<=altlo
          or val("gain_t_floor")*(val("s_ceil")+err) <= altlo*denom
          or (val("gain_t_floor")*(val("s_ceil")+err))**2<=altlo**2*Q(m,n),
          "common-cap comparison")
    check(val("gain_s_floor")*min(1,val("s_ceil")+err)<=val("alt_s_floor"),
          "Parseval comparison")
    return len(whole)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--table",type=Path,default=HERE/"comparison.csv")
    args = ap.parse_args()
    with args.table.open() as f:
        cases = list(csv.DictReader(f))
    names = sorted(p.stem for p in (HERE/"records").glob("*.json"))
    check(names and sorted(row["design"] for row in cases)==names,"coverage")
    total = 0
    for row in cases:
        total += audit(row)
        print("verified",row["design"],flush=True)
    print(len(cases),"arrays,",total,"blocks,",2*total,"score checks")


if __name__ == "__main__":
    main()
