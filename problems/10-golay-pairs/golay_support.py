"""Fixed-support search for binary aperiodic pairs of length 2m, m odd.

Python integers are polynomials over F2 with the constant coefficient at bit 0.
Run e.g. python3 golay_support.py 106 3 to test every first-half agreement pattern
with at most three changes, up to reflection of the support.
"""
import argparse
from collections import Counter
from itertools import combinations

from sign_lift import solve


def product(a, b):
    result = 0
    while b:
        coefficient = b & -b
        result ^= a << (coefficient.bit_length() - 1)
        b ^= coefficient
    return result


def remainder(a, modulus):
    while a.bit_length() >= modulus.bit_length():
        a ^= modulus << (a.bit_length() - modulus.bit_length())
    return a


def inverse(a, modulus):
    """Extended Euclidean algorithm, using shifted monomial quotients."""
    b, u, v = modulus, 1, 0
    while a:
        if a == 1:
            return remainder(u, modulus)
        degree = a.bit_length() - b.bit_length()
        if degree < 0:
            a, b, u, v = b, a, v, u
            degree = -degree
        a ^= b << degree
        u ^= v << degree
    return None


def star(x, width):
    return int(format(x, f"0{width}b")[::-1], 2)


def partition(s):
    width = s.bit_length()
    if width == 1:
        return 0
    dual = star(s, width)
    inv = inverse(dual, s)
    if inv is None:
        return None
    u = remainder(inv << (width-1), s)
    if u & ~s:
        return None
    v = s ^ u
    if product(u, star(u, width)) ^ product(v, star(v, width)) != 1 << (width-1):
        raise ArithmeticError("reciprocal parity identity failed")
    return u


def positions(mask):
    return [i for i in range(mask.bit_length()) if mask & (1 << i)]


def masks(n, changes):
    m = n//2
    # Select index 0, then toggle which end of each mirror pair is selected.
    first_half = (1 << m) - 1
    # A cut at i swaps the selected end of every mirror pair from i on.
    flip = {i: ((1 << (n-2*i))-1) << i for i in range(1, m)}
    for count in range(min(changes, m-1) + 1):
        for cuts in combinations(flip, count):
            s = first_half
            for i in cuts:
                s ^= flip[i]
            yield s


def search(n, changes, dimension):
    if n < 2 or n % 4 != 2 or changes < 0:
        raise ValueError("requires length twice a positive odd integer and nonnegative changes")
    counts = Counter()
    for s in masks(n, changes):
        counts["selectors"] += 1
        u = partition(s)
        if u is None:
            counts["parity_rejected"] += 1
            continue
        outcome = solve(n, positions(u), positions(s ^ u), max_dimension=dimension)
        counts[outcome["status"]] += 1
        if outcome["status"] == "sat":
            a, b = outcome["rows"]
            p = [x+y for x,y in zip(a,b)]
            q = [x-y for x,y in zip(a,b)][::-1]
            rows = ([x+y for x,y in zip(p,q)], [x-y for x,y in zip(p,q)])
            if any(abs(x) != 1 for row in rows for x in row):
                raise ArithmeticError("nonbinary reconstruction")
            if any(sum(x*y for row in rows for x,y in zip(row,row[k:]))
                   for k in range(1,n)):
                raise ArithmeticError("failed aperiodic verification")
            print("witness", n, *(''.join('+' if x==1 else '-' for x in row) for row in rows))
            return counts
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("changes", type=int)
    parser.add_argument("--dimension", type=int, default=16)
    args = parser.parse_args()
    print(dict(search(args.n, args.changes, args.dimension)))
