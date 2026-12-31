"""Two mirror-image staircase paths for many distinct odd-sided boxes.

Run python3 -B snakes.py --k 8 to print two pieces and their thin charts.
A value --M m uses the odd integer m itself, including all its prime powers.
With --M m --join, instead draw the connected example for one box.
"""
from argparse import ArgumentParser
from itertools import combinations
from math import prod
import json

from two import factors, parameter


def path(m):
    """List the 8m-1 unit squares in the order visited by the first path."""
    for t in range(4*m):
        if t:
            yield t, t
        yield t + 1 - t % 2, t + t % 2


def generate(m):
    powers = factors(m)
    divisors = sorted(prod(s) for i in range(len(powers)+1)
                      for s in combinations(powers, i))
    left = list(path(m))
    right = [(y+2*m, x) for x,y in left]
    return {"pieces": [left, right], "charts": [[2*d, 4*(m//d), 0, 0] for d in divisors]}


def joined(m):
    """An intact join attaining one target. The shift is -2 modulo four."""
    if type(m) is not int or m<=1 or m%2!=1:
        raise ValueError("M must be an odd integer greater than one")
    first = list(path(m))
    return {"pieces": [first + [(y-2,x) for x,y in first]], "charts": [[2,4*m,0,0]]}


def main():
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--M", type=int, help="an odd integer greater than one")
    group.add_argument("--k", type=int, help="lower bound on the number of boxes")
    parser.add_argument("--size", action="store_true", help="count without expansion")
    parser.add_argument("--expand-large", action="store_true", help="allow more than three million squares")
    parser.add_argument("--join", action="store_true", help="with --M, draw a joined disk for one box")
    args = parser.parse_args()
    if args.join and args.M is None:
        parser.error("Use --M with --join. The joined disk has just one target.")
    try:
        m = parameter(args.k) if args.M is None else args.M
        count = 2**len(factors(m))
    except ValueError as exc:
        parser.error(str(exc))
    if args.size and args.join:
        print(f"M = {m}, one box of size 1 x 1 x {4*m-1}, one disk of {16*m-2:,} squares.")
    elif args.size:
        print(f"M = {m}, {count:,} boxes, {8*m-1:,} squares per disk, {16*m-2:,} in total.")
    elif 16*m-2 > 3_000_000 and not args.expand_large:
        parser.error("Use --size to count or --expand-large to list all squares.")
    else:
        print(json.dumps(joined(m) if args.join else generate(m), separators=(",", ":")))


if __name__ == "__main__":
    main()
