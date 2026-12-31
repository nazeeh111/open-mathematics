"""Check a list of sensor sets simultaneously under every positive row scaling.

Only the supplied integer rows, weights, blocks and multiplicities are read.
The checker does not enumerate the other blocks. The reported bit saving
is a rigorous LOWER bound for minus the base-two logarithm of the weighted
geometric mean of the normalized squared volumes, for every choice of gains.
"""
from fractions import Fraction
from math import comb, factorial, gcd, prod
from pathlib import Path
import argparse
import json


def need(ok, why):
    if not ok:
        raise ValueError(why)


def rows_of(data):
    rows = data.get("rows") if type(data) is dict else None
    need(type(rows) is list and len(rows)>=3 and type(rows[0]) is list,"rows")
    n,m = len(rows),len(rows[0])
    need(2<=m<n and all(type(r) is list and len(r)==m and any(r)
          and all(type(v) is int for v in r) for r in rows),"nonzero integer rows")
    return rows


def block(value,n,m):
    need(type(value) is list and len(value)==m and
         all(type(i) is int and 0<=i<n for i in value)
         and sorted(set(value))==value,"block")
    return tuple(value)


def weights(value,n):
    need(type(value) is list and len(value)==n and
         all(type(i) is int and i>0 for i in value),"positive integer weights")
    return tuple(value)


def determinant(rows):
    """Integer row reduction with common factors removed."""
    mat = [row[:] for row in rows]
    size = len(mat)
    multiplier = Fraction(1)
    for j in range(size):
        k = next((i for i in range(j,size) if mat[i][j]),None)
        if k is None:
            return 0
        if k!=j:
            mat[j],mat[k]=mat[k],mat[j]
            multiplier=-multiplier
        p = mat[j][j]
        for i in range(j+1,size):
            v = mat[i][j]
            if v:
                y = [p*mat[i][l]-v*mat[j][l] for l in range(j+1,size)]
                c = gcd(*y)
                if c==0:
                    return 0
                mat[i][j:] = [0]+[x//c for x in y]
                multiplier *= Fraction(c,p)
    out = multiplier*prod(mat[j][j] for j in range(size))
    need(out.denominator==1,"determinant computation")
    return out.numerator


def stats(rows,w):
    """Gram mass and marginals, omitting one row at a time."""
    n,m = len(rows),len(rows[0])
    total = [[sum(r[i]*r[j]*t for t,r in zip(w,rows,strict=True))
              for j in range(m)] for i in range(m)]
    mass = determinant(total)
    need(mass>0,"column rank")
    marginals = []
    for t,r in zip(w,rows,strict=True):
        omit = [[total[i][j]-t*r[i]*r[j] for j in range(m)] for i in range(m)]
        a = mass-determinant(omit)
        need(0<=a<=mass,"deletion mass")
        marginals.append(Fraction(a,mass))
    need(sum(marginals)==m,"inclusions")
    return mass,marginals


def ceiling(a,b):
    return -((-a)//b)


def log_unit(u,v,k):
    """Integer bounds on 2^k log(u/v) by the odd-power series. 1 <= u/v <= 2."""
    need(v<=u<=2*v and v>0,"reduced logarithm")
    scale = 1<<k
    a,b = u-v,u+v
    if a==0:
        return 0,0
    # Replace z=(u-v)/(u+v) by a dyadic lower endpoint, within one grid step.
    # The derivative of 2 atanh on [0,1/3] is <= 9/4.
    z = scale*a//b
    term = z
    lower = 0
    length = k//3+2
    for j in range(length):
        lower += 2*term//(2*j+1)
        term = (term*z*z)//(scale*scale)
    # In grid units each iterated power loses < 9/8. Each summand
    # loses < 4. The argument error and series tail together cost < 4.
    return lower,lower+4*length+4


def log2_bounds(q,bits):
    """Integers bracketing 2^bits log_2(q) for a positive rational q."""
    a,b = q.numerator,q.denominator
    need(a>0,"positive argument")
    e = a.bit_length()-b.bit_length()
    if e>=0:
        b <<= e
    else:
        a <<= -e
    if a<b:
        a <<= 1
        e -= 1
    if a==b:
        return e<<bits,e<<bits
    lo,hi = log_unit(a,b,bits+20)
    l,h = log_unit(2,1,bits+20)
    need(l>0,"log 2 lower endpoint")
    return (e<<bits)+(lo<<bits)//h, (e<<bits)+ceiling(hi<<bits,l)


def height(rows,bits):
    n,m = len(rows),len(rows[0])
    d = (factorial(m)*max(abs(y) for row in rows for y in row)**m)**2
    # 2^cut >= 2^bits * binom(n,m)*d.
    return (n-1)*((d*comb(n,m)-1).bit_length()+bits)


def verify(data,record,bits=48):
    rows = rows_of(data)
    n,m = len(rows),len(rows[0])
    need(type(bits) is int and 8<=bits<=256,"bits must be in 8..256")
    need(type(record) is dict and set(record)=={"format","contacts"} and
         record["format"]=="uniform-volume-1","record format")
    contacts = record["contacts"]
    need(type(contacts) is list and 1<=len(contacts)<=n,"one to n contacts")
    total = 0
    constant = Fraction(0)
    slope = [Fraction(0)]*n
    cache = {}
    checked = set()
    for rec in contacts:
        need(type(rec) is dict and set(rec)=={"block","weights","mass"},"contact fields")
        j = block(rec["block"],n,m)
        checked.add(j)
        w = weights(rec["weights"],n)
        mass = rec["mass"]
        need(type(mass) is int and mass>0,"positive integer multiplicity")
        total += mass
        if w not in cache:
            d,p = stats(rows,w)
            cache[w] = d,p,[log2_bounds(v,bits) for v in w]
        d,p,logs = cache[w]
        det = determinant([rows[i] for i in j])
        need(det!=0,"listed zero determinant already gives zero")
        value = Fraction(comb(n,m)*det*det*prod(w[i] for i in j),d)
        constant += mass*log2_bounds(value,bits)[1]
        for i in range(n):
            c = mass*(int(i in j)-p[i])
            lo,hi = logs[i]
            constant -= c*(lo if c>=0 else hi)
            slope[i] += c
    need(sum(slope)==0,"common scalar direction")
    growth = sum(max(v,0) for v in slope)
    penalty = height(rows,bits)*growth/total
    # Gap compression costs log2(1+2^-bits) < 2^(1-bits).
    loss = penalty + (Fraction(2,1<<bits) if growth else 0)
    bound = constant/(total*(1<<bits)) + loss
    return dict(saving=-bound, penalty=loss, distinct=len(checked),
                balanced=not growth, contacts=len(contacts),fields=len(cache))


def show(x,digits=9):
    v = x.numerator*10**digits//x.denominator
    sign = "-" if v<0 else ""
    return sign+str(abs(v)//10**digits)+"."+str(abs(v)%10**digits).zfill(digits)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path)
    ap.add_argument("record",type=Path)
    ap.add_argument("--bits",type=int,default=48)
    ap.add_argument("--require-bits",type=Fraction,help="fail if the proved saving is smaller")
    opt = ap.parse_args()
    result = verify(json.loads(opt.source.read_text()),json.loads(opt.record.read_text()),opt.bits)
    val = result["saving"]
    b,f = result["distinct"],result["fields"]
    print(b,"distinct block" if b==1 else "distinct blocks","and",f,
          "weight vector," if f==1 else "weight vectors,",
          "exactly balanced" if result["balanced"] else "bounded slope")
    print("Proved saving at least",show(val),"bits of normalized squared volume.")
    if val>0:
        print("Under every positive scaling at least one listed volume is at most")
        print("2^(-"+show(val/2)+") times the root mean square over all blocks.")
    else:
        print("This estimate does not certify a decrease below the mean.")
    if opt.require_bits is not None:
        need(val>=opt.require_bits,"requested saving not certified")


if __name__=="__main__":
    main()
