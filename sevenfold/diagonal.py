"""A diagonal disk and separate unit squares in one common placement.

Give at least two pairwise coprime odd integers greater than one.
The largest factor controls the spacing of the separate squares.

  python3 -B diagonal.py 3 5 7 > diagonal.json
  python3 -B verify.py diagonal.json --pieces 15 --minimum 7
  python3 -B physical.py diagonal.json --pieces 15 --minimum 7 --seeds seeds.json
  python3 -B walk.py seeds.json --pieces 15 --minimum 7

For 3, 5, 7 the main disk has 404 cells. The fourteen other cells
are separate pieces. The disk by itself is too small for these boxes.
"""
from argparse import ArgumentParser
import json
from math import gcd


def construction(factors):
    """One chart for each nonempty subset, using its product as the first half-period A."""
    factors = list(factors)
    if len(factors) < 2 or any(type(n) != int or n < 3 or n % 2 == 0 for n in factors):
        raise ValueError("supply at least two odd integers greater than one")
    divisors = [1]
    m = 1
    for n in sorted(factors):
        if gcd(m, n) != 1:
            raise ValueError("the factors must be pairwise coprime")
        divisors += [n*d for d in divisors]
        m *= n
    r = max(factors)
    disk = [[0, 1]]
    singles = []
    for x in range(1, m):
        disk.extend([[x, 2*x+j] for j in (-1, 0, 1)])
        j = x % r
        if j == 0:
            singles.append([[x, 2*x+2*m]])
        elif j % 2:
            disk.append([x, 2*x+2])
        else:
            disk.append([x, 2*x-2])
    disk.append([m, 2*m-1])
    charts = [[d, 2*(m//d), 0, 0] for d in sorted(divisors) if d > 1]
    return {"pieces": [disk, *singles], "charts": charts}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("factors", nargs="+", type=int)
    args = parser.parse_args()
    try:
        doc = construction(args.factors)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(doc, separators=(",", ":")))
