"""Generate two translated, congruent disk polyominoes for many boxes."""
from argparse import ArgumentParser
from itertools import combinations
from math import prod, isqrt
import json


def factors(m):
    if type(m) is not int or m <= 1 or not m % 2:
        raise ValueError("M must be an odd integer greater than one")
    f = []
    n = m
    p = 3
    while p*p <= n:
        if n % p == 0:
            e = 1
            while n % p == 0:
                e *= p
                n //= p
            f.append(e)
        p += 2
    if n > 1:
        f.append(n)
    return f


def parameter(k):
    """Least odd M > 1 with at least k coprime ordered factorizations."""
    if type(k) is not int or k < 1:
        raise ValueError("k must be positive")
    m, p, count = 1, 3, 1
    while m == 1 or count < k:
        if all(p % t for t in range(3, 1 + isqrt(p), 2)):
            m *= p
            count *= 2
        p += 2
    return m


def generate(m):
    pp = factors(m)
    divisors = sorted(prod(z) for i in range(len(pp)+1) for z in combinations(pp, i))
    cells = [(0, 1)]
    for n in range(m):
        if n:
            cells.append((3*n, 2*n))
            if n % 2 == 0:
                cells.extend([(3*n, 2*n-1), (3*n, 2*n+1)])
        cells.extend([(3*n+1, 2*n), (3*n+1, 2*n+1),
                      (3*n+2, 2*n+1), (3*n+2, 2*n+2)])
    return {"pieces": [sorted(cells), sorted((x+3*m, y) for x,y in cells)],
            "charts": [[3*d, 2*(m//d), 0, 0] for d in divisors]}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--M", type=int, help="an odd integer > 1")
    group.add_argument("--k", type=int, help="request at least this many different boxes")
    parser.add_argument("--size", action="store_true", help="count the targets and squares without expanding either disk")
    parser.add_argument("--expand-large", action="store_true", help="allow listing more than three million squares")
    args = parser.parse_args()
    try:
        m = parameter(args.k) if args.M is None else args.M
        count = 2**len(factors(m))
    except ValueError as exc:
        parser.error(str(exc))
    if args.size:
        print(f"M = {m}, {count:,} boxes, {6*m-1:,} squares per disk, {12*m-2:,} squares in total.")
    elif 12*m-2 > 3_000_000 and not args.expand_large:
        parser.error(f"{12*m-2:,} squares. Use --size for the compact count or --expand-large to expand.")
    else:
        print(json.dumps(generate(m),separators=(",", ":")))
