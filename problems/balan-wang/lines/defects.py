"""Reproduce the line counts and the predicted loss for a Paley array.

Field elements are encoded by their coefficients in increasing powers, with
the constant in the least significant base-p digit. The polynomial default
is chosen by searching for an irreducible one of the requested degree.
Use the generated JSON as input to the separate integer matrix check.
"""

import argparse
import json
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path


def need(test, why):
    if not test:
        raise ValueError(why)


def decode(x, p, r):
    return [(x // p**i) % p for i in range(r)]


def encode(digits, p):
    return sum(x * p**i for i, x in enumerate(digits))


def divide(poly, mod, p):
    """Remainder after division by a monic polynomial."""
    a = list(poly)
    while len(a) >= len(mod):
        t = a.pop()
        for i, z in enumerate(reversed(mod[:-1])):
            a[-1 - i] = (a[-1 - i] - z * t) % p
    return a


def first_modulus(p, r):
    candidates = [
        [*a, 1]
        for k in range(1, r // 2 + 1)
        for a in product(range(p), repeat=k)
        if a[0]
    ]
    for x in range(1, p**r):
        if x % p:
            poly = decode(x, p, r) + [1]
            if all(any(divide(poly, f, p)) for f in candidates):
                return poly
    raise ArithmeticError("no irreducible polynomial")


def mult(x, y, f, p):
    a = [0] * (2 * len(x) - 1)
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            a[i + j] += u * v
    return divide([t % p for t in a], f, p)


def line_defects(p, selected):
    """p odd. Entries are 0/1 indicators grouped by consecutive p-sets."""
    k = (p - 1) // 2
    counts = [sum(selected[i : i + p]) for i in range(0, len(selected), p)]
    low = sum(max(k - x, 0) for x in counts)
    high = sum(max(x - k - 1, 0) for x in counts)
    return low, high, dict(sorted(Counter(counts).items()))


def record(p, r):
    need(
        type(p) is int
        and p >= 3
        and p % 2 == 1
        and all(p % i for i in range(2, isqrt(p) + 1)),
        "odd prime required",
    )
    need(
        type(r) is int and r >= 2 and (p % 4 == 1 or r % 2 == 0),
        "need exponent >=2 and q=1 mod 4",
    )
    q = p**r
    f = first_modulus(p, r)
    squares = {encode(mult(a, a, f, p), p) for a in product(range(p), repeat=r)}
    need(0 in squares and len(squares) == (q + 1) // 2, "residues")
    plus = [int(x in squares) for x in range(q)]
    minus = [int(x == 0 or x not in squares) for x in range(q)]
    d, d_hi, rows = line_defects(p, plus)
    e, e_hi, other = line_defects(p, minus)
    # Trace of multiplication in the indicated power basis.
    basis = [decode(p**j, p, r) for j in range(r)]
    tr = [sum(mult(a, b, f, p)[j] for j, b in enumerate(basis)) % p for a in basis]
    need(any(tr), "zero trace")

    def trace(x):
        return sum(t * u for t, u in zip(tr, decode(x, p, r), strict=True)) % p

    # On a square of a prime the large-count test is stronger.
    # The k+1 cosets must be shortened to a half-set. For r>=3 it
    # is the k-coset calculation that certifies simultaneous loss.
    high = r == 2
    if high:
        d, e = d_hi, e_hi
    k = p // 2 + int(high)
    I = [x for x in range(q) if trace(x) < k]
    need(len(I) == k * (q // p), "coset size")
    B = sorted((I + [x for x in range(q) if trace(x) >= k])[: (q + 1) // 2])
    need(max(e, d) > 0, "missing obstruction")
    if r >= 3:
        need(
            min(d, e) > 0 and 1000**2 * min(d, e) ** 2 * p >= q * q, "simultaneous loss"
        )
    if r % 2:
        need(e == d, "opposite signs")
    if r == 3:
        need(
            max(0, (p - 1) * (q // p - 1) - 4 * d) ** 2 <= 64 * p * d * d,
            "cubic lower bound",
        )
    return {
        "p": p,
        "r": r,
        "modulus": f,
        "trace": tr,
        "cosets": k,
        "defects": sorted([d, e]),
        "counts": [sorted(rows.items()), sorted(other.items())],
        "base": I,
        "block": B,
    }


def save(dest, obj):
    dest.parent.mkdir(exist_ok=True, parents=True)
    payload = json.dumps(obj, separators=(",", ":")) + "\n"
    if dest.exists():
        need(dest.read_text() == payload, "incompatible certificate")
    else:
        with dest.open("x") as f:
            f.write(payload)
    need(dest.read_text() == payload, "readback")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", type=int, nargs="+", help="p r pairs")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if len(args.parameters) % 2:
        parser.error("supply p and r in pairs")
    for p, r in zip(args.parameters[::2], args.parameters[1::2], strict=True):
        obj = record(p, r)
        print(
            p**r,
            obj["modulus"],
            obj["trace"],
            obj["defects"],
            obj["counts"][0],
            flush=True,
        )
        if args.output:
            save(args.output / f"q{p**r}.json", obj)
