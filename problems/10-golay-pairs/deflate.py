"""Test binary parity layers of all two-seed Turyn products at 260 and 676.

Seeds are Theorem 1.2 of Borwein & Ferguson, Math. Comp. 73 (2004), 967–985.
Bits encode -1, with the first entry in the least significant bit.
"""
from functools import lru_cache
from itertools import product
from math import gcd

from spectral import norm_squared


def pair_from_quads(tokens):
    """P=((+,+),(+,-)), Q=((+,-),(+,+)); * swaps mirror positions."""
    n = 2*len(tokens)
    a = b = 0
    for i, token in enumerate(tokens):
        for row in range(2):
            for side in range(2):
                negative = (row == int('P' in token) and side == int('*' not in token))
                if negative != ('-' in token):
                    bit = 1 << (n-1-i if side else i)
                    if row:
                        b |= bit
                    else:
                        a |= bit
    return a, b


def reverse(bits, n):
    return int(f"{bits:0{n}b}"[::-1], 2)


def variants(pair, n):
    full = (1 << n)-1
    alt = sum(1 << i for i in range(1,n,2))
    for rows in (pair, pair[::-1]):
        for modulation in (0,alt):
            choices = []
            for row in rows:
                row ^= modulation
                choices.append([v ^ sign for v in (row,reverse(row,n)) for sign in (0,full)])
            yield from product(*choices)


@lru_cache(maxsize=2048)
def signature(row, n):
    # Each XOR set bit marks a disagreement among the n-k overlapping signs.
    return tuple(n-k-2*((row ^ (row >> k)) & ((1 << (n-k))-1)).bit_count()
                 for k in range(1,n))


def turyn(inner, outer, m, n):
    # P=(A+B)/2, Q=(A-B)/2. Return PC+QD, QC^rev-PD^rev,
    # where outer polynomials are evaluated at z^m.
    a,b = inner
    c,d = outer
    q = a ^ b
    p = ((1 << m)-1) ^ q
    e = f = 0
    for j in range(n):
        flip_p = p if (c >> j) & 1 else 0
        flip_q = q if (d >> j) & 1 else 0
        e |= (a ^ flip_p ^ flip_q) << (j*m)
        flip_p = 0 if (d >> (n-1-j)) & 1 else p
        flip_q = q if (c >> (n-1-j)) & 1 else 0
        f |= (a ^ flip_p ^ flip_q) << (j*m)
    return e,f


def extract(row, n, parity):
    return sum(((row >> i) & 1) << (i//2) for i in range(parity,n,2))


def complementary(x, y, n):
    return all(a+b == 0 for a,b in zip(signature(x,n),signature(y,n)))


def arbitrary_mate_obstruction(row, n):
    signs = tuple(1-2*((row >> j) & 1) for j in range(n))
    # Use floating point only to choose candidate rational unit points.
    # The decision uses the exact integer norm evaluated by Horner's rule.
    denominator = 128
    for k in range(denominator+1):
        u, v, t = denominator**2-k*k, 2*k*denominator, denominator**2+k*k
        g = gcd(gcd(u,v),t)
        for direction in (-1,1):
            point = (direction*u//g,v//g,t//g)
            z = complex(point[0],point[1])/point[2]
            value = 0j
            for a in signs:
                value = value*z + a
            if abs(value)**2 > 2*n:
                top, bottom = norm_squared(signs,point)
                if top > 2*n*bottom:
                    return True
    return False


def main():
    quads = {
        10: ["P P -P Q Q*", "P Q -Q* P* Q"],
        26: ["P P P Q -P P P -Q -P P -P Q Q*"],
    }
    seeds = {n: {p for spec in specs for p in variants(pair_from_quads(spec.split()),n)}
             for n,specs in quads.items()}
    if len(seeds[10]) != 128 or len(seeds[26]) != 64:
        raise ArithmeticError("incomplete seed orbit")
    for n, orbit in seeds.items():
        if not all(complementary(a,b,n) for a,b in orbit):
            raise ArithmeticError("seed transcription failed")
    pools = {130:set(),338:set()}
    for m,n in ((10,26),(26,10),(26,26)):
        size = m*n
        products = {turyn(x,y,m,n) for x in seeds[m] for y in seeds[n]}
        for e,f in products:
            if not complementary(e,f,size):
                raise ArithmeticError("Turyn product failed")
            for row in (e,f):
                for parity in (0,1):
                    pools[size//2].add(extract(row,size,parity))
        print(f"{m} x {n}: {len(seeds[m])*len(seeds[n])} inputs, {len(products)} distinct products")
    for n,rows in pools.items():
        # Pooling also permits layers drawn from different product pairs.
        by_signature = {signature(row,n):row for row in rows}
        for s,row in by_signature.items():
            mate = by_signature.get(tuple(-v for v in s))
            if mate is not None:
                raise RuntimeError(f"witness at {n}: {row}, {mate}")
        print(f"length {n}: {len(rows)} distinct layers, {len(by_signature)} signatures, zero matches")
        excluded = sum(arbitrary_mate_obstruction(row,n) for row in by_signature.values())
        if excluded != len(by_signature):
            raise ArithmeticError("spectral certification incomplete")
        print(f"  signatures individually above the exact spectral bound: {excluded}")


if __name__ == "__main__":
    main()
