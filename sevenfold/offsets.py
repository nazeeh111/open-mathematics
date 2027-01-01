"""Exact arithmetic of thin charts when one placement is used for all targets.

The table lists possible allocations of powers of two. For any allocation
with positive targets the generator attains that count using separated
single squares. The two-disk constructions are in two.py and snakes.py.

  python3 -B offsets.py --product 210 --power 0 > seven-separated.json
  python3 -B verify.py seven-separated.json --pieces 418 --minimum 7
  python3 -B offsets.py --through 420 --minimum 7
  python3 -B offsets.py --decode certificates/offsets-34.json
"""
from argparse import ArgumentParser
from collections import Counter
import json
from math import isqrt
from pathlib import Path


def split(n):
    """Return the exponent of two and the odd part."""
    if type(n) is not int or n < 1:
        raise ValueError("expected a positive integer")
    shift = (n & -n).bit_length() - 1
    return shift, n >> shift


def options(n, alpha):
    """A single allocation, with repetitions of the same box removed."""
    valuation, odd = split(n)
    if type(alpha) is not int or not 0 <= alpha <= valuation:
        raise ValueError("the exponent must lie between 0 and the exponent in N")
    a, b = 1 << alpha, 1 << (valuation - alpha)
    divisors = set()
    for d in range(1, isqrt(odd) + 1):
        if odd % d == 0:
            divisors.update([d, odd // d])
    pairs = []
    for d in sorted(divisors):
        x, y = a*d, b*(odd//d)
        if min(x, y) >= 2 and (a != b or x <= y):
            pairs.append((x, y))
    return pairs


def table(limit, minimum=7):
    """Exchange the axes once for the whole family, so alpha <= beta."""
    if min(limit, minimum) < 1:
        raise ValueError("expected positive limit and minimum")
    for n in range(1, limit+1):
        v, _ = split(n)
        for alpha in range(v//2 + 1):
            pairs = options(n, alpha)
            if len(pairs) >= minimum:
                yield n, alpha, v-alpha, pairs


def prime_powers(m):
    p = 3
    while p*p <= m:
        if m % p == 0:
            prime_power = 1
            while m % p == 0:
                m //= p
                prime_power *= p
            yield p, prime_power
        p += 2
    if m > 1:
        yield m, m


def digit_permutation(m):
    """Reverse centered base-p digits independently on every prime power."""
    if split(m)[0]:
        raise ValueError("the digit modulus must be odd")
    factors = []
    for p, power in prime_powers(m):
        cofactor = m // power
        factors.append((p, power, cofactor * pow(cofactor, -1, power)))

    def reverse(x):
        answer = 0
        for p, power, weight in factors:
            value = x % power
            acc = 0
            while power > 1:
                digit = (value + p//2) % p - p//2
                value = (value - digit) // p
                acc = p * acc + digit
                power //= p
            answer += acc * weight
        return answer % m

    return [reverse(x) for x in range(m)]


def separated(n, alpha):
    """Generate a simultaneous covering for one chosen factor allocation."""
    pairs = options(n, alpha)
    if not pairs:
        raise ValueError("this allocation gives no positive volume box")
    valuation, m = split(n)
    a, b = 1 << alpha, 1 << (valuation - alpha)
    width, height = 2*a*m, 2*b*m
    reverse = digit_permutation(m)
    pieces = []
    for r in range(2*a):
        for t in range(2*b):
            for i, j in enumerate(reverse):
                x, y = (r*m + 2*a*i) % width, (t*m + 2*b*j) % height
                # Keep the smaller of a point and its negative, omitting ties.
                if (x, y) < (-x % width, -y % height):
                    pieces.append([[x + len(pieces)*2*width, y]])
    if len(pieces) != 2*n-2:
        raise ValueError("signed multiplicity")
    return {"pieces": pieces, "charts": [[x, y, 0, 0] for x, y in pairs]}


def read_axis(coords):
    """Read a power of two and an offset directly from the column counts."""
    if not coords or len(coords) % 2:
        raise ValueError("a positive even number of cells is required")
    h, u = 1, 0
    n = len(coords)//2 + 1
    while True:
        if n % h:
            raise ValueError("inconsistent doubling")
        values = Counter(i % (2*h) for i in coords)
        a, b = values[u], values[u+h]
        if a+b != 2*n//h - 2 or abs(a-b) not in (0, 2):
            raise ValueError("no chart fits these counts")
        if a == b:
            return h, u
        if b < a:
            u += h
        h *= 2


def decode(pieces):
    """A necessary test. Passing it does not establish coverage."""
    cells = [p for piece in pieces for p in piece]
    if not cells or any(not isinstance(p, (list, tuple)) or len(p) != 2 or
                        any(type(i) is not int for i in p) for p in cells):
        raise ValueError("expected a nonempty list of integer pairs")
    x, y = zip(*cells)
    axes = read_axis(x), read_axis(y)
    power, _ = split(len(cells)//2 + 1)
    if axes[0][0] * axes[1][0] != 1 << power:
        raise ValueError("powers of two disagree with area")
    return axes


def main():
    p = ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--product", type=int, help="N = A times B")
    group.add_argument("--through", type=int, help="last value of N in the table")
    group.add_argument("--decode", type=Path, help="read the two axes of a JSON cell list")
    p.add_argument("--power", type=int, help="exponent of two assigned to A")
    p.add_argument("--minimum", type=int, help="minimum number of targets for the table")
    args = p.parse_args()
    if args.power is not None and args.product is None:
        p.error("--power is for --product")
    if args.minimum is not None and args.through is None:
        p.error("--minimum is for --through")
    try:
        if args.decode is not None:
            data = json.loads(args.decode.read_text(encoding="utf-8"))
            for label, (q, r) in zip(("x", "y"), decode(data["pieces"])):
                print(f"{label} power {q}, offset {r} modulo {q}")
        elif args.through is not None:
            for n, a, b, pairs in table(args.through, 7 if args.minimum is None else args.minimum):
                print(f"N={n} area={2*n-2} powers=({1<<a},{1<<b}) targets={len(pairs)}")
        else:
            data = separated(args.product, 0 if args.power is None else args.power)
            print(json.dumps(data, separators=(",", ":")))
    except (ValueError, TypeError, KeyError, OSError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()
