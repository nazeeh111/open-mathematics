"""Exact reciprocal-factor search for parity partitions at lengths divisible by four.

Use --estimate to count short-factor assignments before rank/consistency tests.
Polynomial masks are little-endian bit vectors over F2.
"""
import argparse
from collections import Counter
from golay_support import product, remainder, star


def quotient(a, b):
    q = 0
    while a.bit_length() >= b.bit_length():
        k = a.bit_length() - b.bit_length()
        a ^= b << k
        q ^= 1 << k
    if a:
        raise ValueError("inexact polynomial division")
    return q


def gcd(a, b):
    while b:
        a, b = b, remainder(a, b)
    return a


def factors_squarefree(f):
    """Berlekamp fixed subspace, split by the binary idempotents."""
    d = f.bit_length() - 1
    if not d:
        return []
    basis = {}
    idempotents = []
    for i in range(d):
        v, tag = remainder(1 << (2*i), f) ^ (1 << i), 1 << i
        while v:
            j = v.bit_length() - 1
            if j not in basis:
                basis[j] = v, tag
                break
            p, t = basis[j]
            v, tag = v ^ p, tag ^ t
        if not v:
            idempotents.append(tag)
    factors = [f]
    for z in idempotents:
        parts = []
        for atom in factors:
            a = gcd(z, atom)
            parts.extend([atom] if a in (1, atom) else [a, quotient(atom, a)])
        factors = parts
    if len(factors) != len(idempotents):
        raise ArithmeticError("incomplete squarefree factorization")
    return factors


def splits(n):
    if n < 4 or n % 4:
        raise ValueError("expected a positive multiple of four")
    power = n & -n
    odd = n // power
    factors = [(3, power-1)] + [(f, power) for f in factors_squarefree((1<<odd)-1)]
    allones = (1<<n)-1
    def visit(i, p):
        d = p.bit_length()-1
        if 2*d > n-1:
            return
        if i == len(factors):
            if p.bit_count()%2 or p != star(p,d+1):
                return
            q = quotient(allones, p)
            if q.bit_count()%2 == 0 and q == star(q,q.bit_length()):
                yield p, q
            return
        f, exp = factors[i]
        for _ in range(exp+1):
            yield from visit(i+1,p)
            p = product(p,f)
    yield from visit(0,1)


def half_choices(p):
    d = p.bit_length()-1
    high = p >> (d//2+1) << (d//2+1)
    base = 1 | (high ^ (1<<d))
    flips = [(1<<i)|(1<<(d-i)) for i in range(1,d//2+1)]
    for j in range(1<<len(flips)):
        if j:
            base ^= flips[(j & -j).bit_length()-1]
        yield base


def affine(rows, n):
    basis = {}
    for row in rows:
        while row > 1:
            i = row.bit_length()-2
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]
        if row == 1:
            return
    free = [i for i in range(n) if i not in basis]
    for j in range(1<<len(free)):
        v = sum(((j>>k)&1)<<i for k,i in enumerate(free))
        for i in sorted(basis):
            r = basis[i]
            v |= (((r>>1 & v).bit_count() ^ r)&1)<<i
        yield v


def partitions(n):
    full = (1 << n)-1
    for p, q in splits(n):
        d,e = p.bit_length()-1,q.bit_length()-1
        for a in half_choices(p):
            b = star(a,d+1)
            t = product(b,q)
            rows = [3]  # constant coefficient g[0]=1
            for i in range((e+1)//2):
                rows.append(((1<<i | 1<<(e-i))<<1) | ((q>>i)&1))
            for k in range(n):
                f = a if t>>k&1 else b
                mask = sum(((f>>(k-i))&1)<<i for i in range(max(0,k-d),min(e,k)+1))
                rows.append(mask << 1)
            for g in affine(rows,e+1):
                s = product(g,p)
                # t has bit zero unset (the padded reciprocal b starts with zero).
                # Complementing t normalizes it. Exchanging the factors restores
                # the orientation in which q was the short rather than long side.
                yield s, t ^ full
                yield t ^ full, s


def direct(n):
    full = (1<<n)-1
    options = [a for a in half_choices(full)]
    for s in options:
        for t in options:
            if product(s,t)==product(full,s&t):
                yield s,t


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--estimate", action="store_true")
    parser.add_argument("--direct-check", action="store_true")
    args = parser.parse_args()
    if args.estimate:
        ds = Counter(p.bit_length()-1 for p,q in splits(args.n))
        print("factorizations", sum(ds.values()), "short-mask assignments",
              sum(c*(1<<(d//2)) for d,c in ds.items()))
    else:
        pairs = sorted(set(partitions(args.n)))
        if args.direct_check and pairs != sorted(set(direct(args.n))):
            raise ArithmeticError("factor and direct enumeration differ")
        for s,t in pairs:
            print(hex(s),hex(t))
