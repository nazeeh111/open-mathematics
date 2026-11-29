"""Audit nonregular pairs at length 4p for p=5 mod 8, with 2 primitive mod p.

python3 search4p.py 5 13 29 37
Optional speedup (equivalent parity equations, three 64-bit words):
c++ -std=c++17 -O3 -shared -fPIC search4p_filter.cpp -o search4p_filter.local.so
python3 search4p.py --library ./search4p_filter.local.so 5 13 29 37
Classifying regular pairs uses the length-2p problem separately.
"""

import argparse
from collections import Counter
import ctypes
from math import isqrt
from pathlib import Path

from search116 import parity_space, regular_masks
from sign_lift import solve


def templates(p):
    full = (1 << p) - 1
    odd = sum(1 << j for j in range(1, p, 2))
    for kind in (0, 1):
        for seed in range(1, 1 << ((p + 1) // 2), 2):
            a = seed
            for j in range(p // 2):
                if ((seed ^ (odd if kind else 0)) >> j) & 1:
                    a |= 1 << (p - 1 - j)
            b = a ^ (odd if kind else full)
            high = full if kind else 0
            yield kind, a | (b << p) | ((a ^ high) << (2 * p)) | ((b ^ high) << (3 * p))


def recover(sparse):
    x, y = sparse
    pos = [a + b for a, b in zip(x, y)]
    neg = [a - b for a, b in zip(x, y)][::-1]
    return [a + b for a, b in zip(pos, neg)], [a - b for a, b in zip(pos, neg)]


def verify(rows):
    x, y = rows
    if len(x) != len(y) or any(abs(t) != 1 for row in rows for t in row):
        raise ArithmeticError("invalid binary pair")
    if any(
        sum(a * b for row in rows for a, b in zip(row, row[k:]))
        for k in range(1, len(x))
    ):
        raise ArithmeticError("nonzero aperiodic residual")


def encode(rows):
    return tuple(sum((v < 0) << i for i, v in enumerate(row)) for row in rows)


def search(p, library, sign_limit):
    if (
        p % 8 != 5
        or any(p % j == 0 for j in range(2, isqrt(p) + 1))
        or next(j for j in range(1, p) if pow(2, j, p) == 1) != p - 1
    ):
        raise ValueError("requires prime p = 5 mod 8 with primitive root 2")
    n = 4 * p
    counts = Counter()
    seen = set()
    regular = regular_masks(n)
    for kind, s in templates(p):
        counts[kind, "total"] += 1
        if s in regular:
            counts[kind, "regular S"] += 1
            continue
        space = None
        if library:
            words = [(s >> k) & ((1 << 64) - 1) for k in (0, 64, 128)]
            dim = library(n, *words)
            if dim < -1:
                raise ArithmeticError("input outside accelerator domain")
        else:
            space = parity_space(s, n)
            dim = -1 if space is None else len(space[1])
        if dim == -1:
            counts[kind, "no partition"] += 1
            continue
        if kind == 0 and dim == 0:
            # U,V consist of the same selected positions in opposite halves.
            # This always gives one feasible partition, unique when dim=0.
            counts[kind, "unique default, regular T"] += 1
            continue
        if space is None:
            space = parity_space(s, n)
        if space is None or len(space[1]) != dim:
            raise ArithmeticError(
                "parity accelerator disagrees with independent solver"
            )
        u, basis = space
        for i in range(1 << dim):
            if i:
                u ^= basis[(i & -i).bit_length() - 1]
            v = s ^ u
            t = v | int(f"{u:0{n}b}"[::-1], 2)
            if t in regular:
                counts[kind, "regular T"] += 1
                continue
            result = solve(
                n,
                [j for j in range(n) if (u >> j) & 1],
                [j for j in range(n) if (v >> j) & 1],
                sign_limit,
            )
            counts[kind, result["status"], result["dimension"]] += 1
            if result["status"] == "sat":
                rows = recover(result["rows"])
                verify(rows)
                seen.add(encode(rows))
            elif result["status"] != "unsat":
                print("unresolved", n, hex(s), hex(u), result["dimension"], flush=True)
    print(n, sorted(counts.items(), key=str), flush=True)
    for pair in sorted(seen):
        print("exact nonregular witness", n, *map(hex, pair))
    return seen


def control(p, seen):
    from deflate import pair_from_quads, variants

    if p == 5:
        canonical = pair_from_quads("P Q Q P -P P Q* -P* -P* P".split())
        if not seen.intersection(variants(canonical, 20)):
            raise ArithmeticError("primitive length-20 control absent")
        print("Recovered primitive length-20 class of Borwein and Ferguson")
    elif p == 13:
        seed = pair_from_quads("P P P Q -P P P -Q -P P -P Q Q*".split())
        a, b = ([1 - 2 * ((z >> i) & 1) for i in range(26)] for z in seed)
        x = [value for pair in zip(a, b) for value in pair]
        y = [value if i % 2 == 0 else -value for i, value in enumerate(x)]
        verify((x, y))
        selector = sum((v == w) << j for j, (v, w) in enumerate(zip(x, y)))
        if selector not in regular_masks(52):
            raise ArithmeticError("regular selector control failed")
        print("Verified regular length-52 control", *map(hex, encode((x, y))))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", nargs="+", type=int)
    parser.add_argument("--library", type=Path)
    parser.add_argument("--sign-limit", type=int, default=22)
    args = parser.parse_args()
    rank = None
    if args.library:
        rank = ctypes.CDLL(str(args.library.resolve())).partition_dimension
        rank.argtypes = [ctypes.c_int] + [ctypes.c_uint64] * 3
        rank.restype = ctypes.c_int
    for p in args.p:
        control(p, search(p, rank, args.sign_limit))
