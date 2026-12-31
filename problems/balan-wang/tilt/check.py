"""Verify a worst-volume design and its stability consequences using integers.

The input matrix has exact integer rows. A weight is the square of a
multiplier on the original row. Orthonormalize the columns after scaling.
All comparisons, including bounds valid for every optimizing design,
are obtained here without an optimizer, array package, or empirical tolerance.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb, isqrt, prod
from pathlib import Path
import argparse
import json


def need(condition, why):
    if not condition:
        raise ValueError(why)


def array(rows):
    need(type(rows) is list and len(rows) >= 3 and type(rows[0]) is list, "rows")
    n, m = len(rows), len(rows[0])
    need(n > m >= 2 and all(type(row) is list and len(row) == m and any(row)
         and all(type(t) is int for t in row) for row in rows), "integer array")
    return n, m


def weights(w, n):
    need(type(w) is list and len(w) == n and all(type(v) is int and v > 0
         for v in w), "positive integer weights")


def block(b, n, m):
    need(type(b) is list and len(b) == m and all(type(i) is int and 0 <= i < n
         for i in b) and b == sorted(set(b)), "expected an increasing block")
    return tuple(b)


def det(rows):
    """Bareiss elimination. Return the signed determinant, including zero."""
    a = [r[:] for r in rows]
    n = len(a)
    prev = sign = 1
    for i in range(n-1):
        k = next((j for j in range(i, n) if a[j][i]), None)
        if k is None:
            return 0
        if i != k:
            sign = -sign
            a[i], a[k] = a[k], a[i]
        t = a[i][i]
        for j in range(i+1, n):
            for l in range(i+1, n):
                u, left = divmod(t*a[j][l] - a[j][i]*a[i][l], prev)
                need(not left, "inexact elimination")
                a[j][l] = u
        prev = t
    return sign*a[-1][-1]


def masses(rows, w):
    """Integer numerators in the Cauchy-Binet expansion."""
    n, m = array(rows)
    weights(w, n)
    volumes = {}
    for b in combinations(range(n), m):
        z = det([rows[i] for i in b])
        need(z != 0, f"singular block {b}")
        volumes[b] = z*z*prod(w[i] for i in b)
    return volumes


def inclusions(n, pairs):
    z = [0]*n
    d = 0
    for b, v in pairs:
        d += v
        for i in b:
            z[i] += v
    return [F(v, d) for v in z]


def balance(n, p, c):
    """Smallest fraction of an arbitrary distribution needed for exact balance."""
    rho = F(0)
    for i in range(n):
        if c[i] > 0:
            rho = max(rho, 1-p[i]/c[i])
        if c[i] < 1:
            rho = max(rho, (p[i]-c[i])/(1-c[i]))
    need(0 <= rho <= 1 and all(0 <= a-(1-rho)*b <= rho
         for a,b in zip(p,c,strict=True)), "marginal correction")
    return rho


def envelope(vol, n, dual):
    """Return the trial minimum, a KL upper bound and a residual weight."""
    tot = sum(vol.values())
    p = inclusions(n, vol.items())
    c = inclusions(n, dual.items())
    rho = balance(n, p, c)
    u = F(sum(mass*vol[b] for b,mass in dual.items()), sum(dual.values())*tot)
    bits = max(0, u.denominator.bit_length()-u.numerator.bit_length()+1)
    need(u > 0 and (u.numerator << bits) >= u.denominator, "log bound")
    # exp(rho * log(1/u)) <= 1/(1 - rho*bits) if the denominator is positive.
    # The bound 1 always works for the entropy comparison, even for a poor dual.
    limit = min(F(1), u/(1-rho*bits)) if rho*bits < 1 else F(1)
    lower = F(min(vol.values()), tot)
    need(lower <= limit, "empty interval")
    return lower, limit, rho, max(p)


def gram(rows, w, labels):
    m = len(rows[0])
    return [[sum(w[k]*rows[k][i]*rows[k][j] for k in labels)
             for j in range(m)] for i in range(m)]


def above(part, total, t):
    """Is the minimum generalized singular value strictly greater than t?"""
    n = len(total)
    a = [[t.denominator**2*v - t.numerator**2*z
          for v,z in zip(u,r,strict=True)] for u,r in zip(part,total,strict=True)]
    prev = 1
    for i in range(n):
        s = a[i][i]
        if s <= 0:
            return False
        for j in range(i+1,n):
            for k in range(j,n):
                a[j][k],rem = divmod(s*a[j][k] - a[i][j]*a[i][k], prev)
                need(not rem, "Gram division")
        prev = s
    return True


def bracket(rows, w, b, digits):
    n, m = array(rows)
    weights(w, n)
    total = gram(rows,w,range(n))
    part = gram(rows,w,b)
    den = 10**digits
    lo, hi = 0, den
    while hi-lo > 1:
        x = (hi+lo)//2
        if above(part,total,F(x,den)):
            lo = x
        else:
            hi = x
    # A suggested block need not be worst. Find a worse one if necessary.
    for other in combinations(range(n),m):
        z = gram(rows,w,other)
        if not above(z,total,F(lo,den)):
            left, right = 0, lo
            while right-left > 1:
                x = (right+left)//2
                if above(z,total,F(x,den)):
                    left = x
                else:
                    right = x
            lo, hi, b = left, right, other
    need(lo > 0, "increase --digits to certify a positive score")
    need(not above(gram(rows,w,b),total,F(hi,den)), "unverified upper endpoint")
    return F(lo,den), F(hi,den), b


def root(q, digits, upper=False):
    """Exact outward rounding of the square root on a decimal grid."""
    den = 10**digits
    a = q.numerator*den**2
    k = isqrt(a//q.denominator)
    if upper and k*k*q.denominator < a:
        k += 1
    return F(k,den)


def shift(achieved, entropy_limit, score_hi, cap2, n, m, digits):
    eps = root(1-achieved/entropy_limit, digits+4, True)
    cap = max(root(F(m,n),digits+4),root(cap2,digits+4)-eps)
    need(cap > 0, "increase precision for the row cap")
    return eps, min(F(1),score_hi+eps), min(F(1),(score_hi+eps)/cap)


def verify(cert, original=None, digits=11):
    need(type(digits) is int and 1 <= digits <= 75, "digits in 1..75")
    need(type(cert) is dict and set(cert) == {"format","rows","weights","weak","dual"}
         and cert["format"] == "volume-weight-1", "record")
    a, w = cert["rows"], cert["weights"]
    n, m = array(a)
    if original is not None:
        need(type(original) is dict, "row source")
        array(original.get("rows"))
        need(a == original["rows"], "row mismatch")
    b = block(cert["weak"],n,m)
    weights(w,n)
    z = cert["dual"]
    need(type(z) is list and z, "dual contacts")
    dual = {}
    for rec in z:
        need(type(rec) is list and len(rec) == 2, "dual term")
        j, k = block(rec[0],n,m), rec[1]
        need(type(k) is int and k > 0 and j not in dual, "dual mass or duplicate")
        dual[j] = k
    vol = masses(a,w)
    need(sum(vol.values()) == det(gram(a,w,range(n))), "partition identity")
    lower, entropy, rho, r2 = envelope(vol,n,dual)
    upper = min(entropy,F(1,comb(n,m)))
    slo, shi, weak = bracket(a,w,b,digits)
    eps, worst, common = shift(lower,entropy,shi,r2,n,m,digits)
    return dict(minimum=lower, upper=upper, entropy=entropy, residual=rho,
                radius=eps, cap2=r2, lo=slo, hi=shi, all_parseval=worst,
                all_cap=common, witness=weak, count=len(vol))


def decimal(t, digits, up=False):
    q,r = divmod(t.numerator*10**digits, t.denominator)
    q += int(up and r != 0)
    if not digits:
        return str(q)
    return f"{q//10**digits}.{q%10**digits:0{digits}d}"


def display(out, digits):
    s = lambda k: decimal(out[k],digits)
    t = lambda k: decimal(out[k],digits,True)
    # Relative gap is meaningful even if the probability is below one grid unit.
    print(out['count'], "nonzero minors, upper-endpoint witness", list(out['witness']))
    print("maximal minimum squared volume in",s('minimum'),"to",t('upper'))
    print("relative shortfall <=",decimal(1-out['minimum']/out['upper'],digits,True))
    print("Parseval score in",s('lo'),"to",t('hi'))
    print("every volume optimizer has Parseval score <=",t('all_parseval'))
    print("after a common rescaling to unit row cap <=",t('all_cap'))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("record", type=Path)
    ap.add_argument("--source", type=Path)
    ap.add_argument("--digits", type=int, default=11)
    args = ap.parse_args()
    src = json.loads(args.source.read_text()) if args.source is not None else None
    need(args.source is None or type(src) is dict,"invalid source file")
    display(verify(json.loads(args.record.read_text()),src,args.digits), args.digits)


if __name__ == "__main__":
    main()
