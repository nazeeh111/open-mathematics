"""Check a strict adjacent comparison from a list and a policy.

    node audit/find.mjs 2 6 | python3 -I -B audit/check_list.py 2 6

Roles of the two horizons are fixed by the arguments. Only this file and
the certificate are needed for verification. No grid error estimate or
floating-point optimization is used here.
"""

from fractions import Fraction
from math import comb
import json
import re
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def integer(x):
    require(type(x) is str and re.fullmatch(r"0|[1-9][0-9]*", x), "decimal integer expected")
    return int(x)


def record(fields):
    obj = dict(fields)
    require(len(fields) == len(obj), "duplicate key")
    return obj


def reward(k, n, atoms, length):
    """Bellman maximum over observed atoms and expected capped counts."""
    value = [0] * (k + 1)
    offline = 0
    tickets = 0
    for t in range(n):
        value = [0] + [
            sum(count * max(value[j], value[j-1] + length**t * x) for x, count in atoms)
            for j in range(1, k + 1)
        ]
    # Both quantities are scaled by length**n.
    for i, (x, count) in enumerate(atoms):
        tickets += count
        below = atoms[i+1][0] if i+1 < len(atoms) else 0
        offline += (x - below) * sum(
            min(j, k) * comb(n, j) * tickets**j * (length - tickets)**(n-j)
            for j in range(1, n+1)
        )
    require(0 < value[k] <= offline, "rewards")
    return Fraction(value[k], offline)


def line(k, m, rates, denominator, start):
    """Coverage at 0 and 1 of the affine piece to the right of start / denominator."""
    prev = [(0, 0)] * (m+1)
    for j in range(1, k+1):
        row = [(0, j * denominator**j)]
        for b in range(1, m+1):
            p = rates[(j-1)*m + b-1]
            # Use p on the constant branch, q on the increasing one.
            v = (p, p) if p <= start else (0, denominator)
            row.append(tuple(
                v[i] * denominator**(j+b-1) +
                p * prev[b][i] + (denominator - p) * row[b-1][i]
                for i in (0, 1)
            ))
        prev = row
    return prev[m]


def support(k, t, left, right, b, q, scale):
    """Find a tangent of (b/q) K_{k,t} below the given line at both ends.

    The endpoint values of K's tangent at x are
    k Pr[Bin(t,x)>k] and k+(t-k) Pr[Bin(t,x)<k].
    The first increases and the second decreases with x.
    """
    den = t*t*q
    unit = den**t
    target = b*scale
    lo, hi = 0, den
    while lo <= hi:
        x = (lo + hi)//2
        below = sum(comb(t, i)*x**i*(den-x)**(t-i) for i in range(k))
        above = unit - below - comb(t, k)*x**k*(den-x)**(t-k)
        if target*k*above > left*q*unit:
            hi = x-1
        elif target*(k*unit + (t-k)*below) > right*q*unit:
            lo = x+1
        else:
            return
    raise ValueError("no supporting tangent for this policy and bound")


def verify(k, n, data):
    require(1 <= k < n, "need 1 <= k < n")
    require(type(data) is dict and set(data) == {"k", "n", "atoms", "rates", "bound"},
            "certificate fields")
    require(type(data["k"]) is type(data["n"]) is int and (data["k"], data["n"]) == (k, n),
            "wrong pair")
    length = 512*n**3 if k == 1 else (32*n*n+k-1)//k
    height, rate = 4096*n*n, 4096*n**3
    bound = data["bound"]
    require(type(bound) is list and len(bound) == 2, "bound pair")
    b, q = map(integer, bound)
    require(0 < b <= q, "bound range")
    blocks = data["atoms"]
    require(type(blocks) is list and 1 <= len(blocks) <= 2*k*(n-k)+2, "support")
    atoms = []
    for block in blocks:
        require(type(block) is list and len(block) == 2, "reward and multiplicity")
        x, w = map(integer, block)
        require(x <= length*height and w > 0 and (not atoms or x < atoms[-1][0]), "atom")
        atoms.append((x, w))
    require(sum(w for x, w in atoms) == length, "length")
    require(sum(x*w for x, w in atoms) >= length*height, "mean")
    ratio = reward(k, n, atoms, length)
    require(ratio < Fraction(b, q), "longer law does not separate")
    t = n-1
    m = t-k
    require(type(data["rates"]) is list and len(data["rates"]) == k*m, "rate count")
    rates = list(map(integer, data["rates"]))
    require(all(p <= rate for p in rates), "rate range")
    starts = sorted({0, *rates} - {rate})
    for start in starts:
        left, right = line(k, m, rates, rate, start)
        support(k, t, left, right, b, q, rate**t)
    return (f"v({k},{n}) <= {ratio} < {Fraction(b,q)} <= v({k},{t})"
            f"  [tickets {length}, rewards {len(atoms)}, policy pieces {len(starts)}]")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: python3 -I -B check_list.py k n < certificate.json")
    try:
        print(verify(integer(sys.argv[1]), integer(sys.argv[2]),
                     json.load(sys.stdin, object_pairs_hook=record)))
    except ValueError as exc:
        raise SystemExit(f"Rejected certificate ({exc})") from exc
