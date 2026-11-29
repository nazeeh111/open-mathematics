"""Decide signs for normalized 'seed S_hex T_hex' records of length 2p.

Example: python3 folded_lift.py 13 | python3 fold_signs.py 13
Use --walsh to use character equations even on low-dimensional cases.
Sign bits in witness masks encode -1, first entry at bit zero.
"""

import argparse
from collections import Counter
import sys

from folded_lift import folded
from golay_support import positions, product, star
from search116 import regular_masks
from search4p import encode, recover, verify
from sign_lift import solve


def sign_equations(n, u, v):
    """An edge (i,j) contributes the binary character indexed by 2^i+2^j."""
    eqs = []
    for lag in range(1, n):
        starts = (u & (u >> lag)) | (v & (v >> lag))
        if starts:
            eqs.append({(1 << j) | (1 << (j + lag)): 1 for j in positions(starts)})
    return eqs


def character_solve(eqs):
    """Return a point annihilating every character sum, or None.

    Each equation is sum_m c_m (-1)^<m,x> = 0. Reduction modulo 4 gives
    <xor_{c_m odd} m,x> = (sum c_m)/2 mod 2. At an unresolved branch,
    fixing one character eliminates one binary variable by substitution.
    """
    forced = None
    choice = None
    shortest = None
    for eq in eqs:
        if not eq:
            continue
        constant = eq.get(0, 0)
        capacity = sum(abs(c) for m, c in eq.items() if m)
        total = sum(eq.values())
        if abs(constant) > capacity or total % 2:
            return None
        mask = 0
        for m, c in eq.items():
            if c % 2:
                mask ^= m
        rhs = (total // 2) % 2
        if mask:
            forced = (mask, rhs)
        elif rhs:
            return None
        if not capacity:
            continue
        if abs(constant) == capacity:
            m, c = next((m, c) for m, c in eq.items() if m)
            forced = (m, int((c > 0) == (constant > 0)))
        if shortest is None or len(eq) < shortest:
            shortest = len(eq)
            choice = max((m for m in eq if m), key=lambda m: abs(eq[m]))
    if choice is None:
        return 0

    mask, values = (forced[0], (forced[1],)) if forced else (choice, (0, 1))
    pivot = mask & -mask
    for value in values:
        reduced = []
        for eq in eqs:
            row = {}
            for m, c in eq.items():
                if m & pivot:
                    m ^= mask
                    if value:
                        c = -c
                row[m] = row.get(m, 0) + c
            row = {m: c for m, c in row.items() if c}
            if row:
                reduced.append(row)
        x = character_solve(reduced)
        if x is not None:
            if value ^ ((mask & x).bit_count() % 2):
                x |= pivot
            return x
    return None


def decide(p, seed, s, t, walsh=False):
    n = 2 * p
    full = (1 << n) - 1
    if p < 3 or p % 2 == 0 or not 0 <= seed < (1 << (p // 2)):
        raise ValueError("expected odd half-length and valid fold seed")
    for m in (s, t):
        if not (0 <= m <= full and m & 1 and (m ^ star(m, n)) == full):
            raise ValueError("expected normalized mirror selector")
    if (s >> p) ^ (s & ((1 << p) - 1)) != folded(p, seed):
        raise ValueError("S has a different fold")
    if product(s, t) ^ product(full, s & t) != 1 << (n - 1):
        raise ValueError("ordinary polynomial identity failed")
    if s in regular_masks(n) or t in regular_masks(n):
        # A regular selector compresses to a binary Golay pair of odd length p>1.
        # The center would then violate the mirror condition.
        return "regular", None, None
    u, v = s & ~t, s & t
    result = solve(n, positions(u), positions(v), max_dimension=0 if walsh else 17)
    rank = result["dimension"]
    if walsh or result["status"] == "unknown":
        signs = character_solve(sign_equations(n, u, v))
        if signs is None:
            return "character-unsat", rank, None
        sparse = [
            [(1 - 2 * ((signs >> i) & 1)) if (m >> i) & 1 else 0 for i in range(n)]
            for m in (u, v)
        ]
    elif result["status"] == "unsat":
        return "sign-unsat", rank, None
    else:
        sparse = result["rows"]
    rows = recover(sparse)
    verify(rows)
    x, y = encode(rows)
    if full ^ (x ^ y) != s or full ^ (x ^ star(y, n)) != t:
        raise ArithmeticError("reconstructed witness selectors disagree")
    return "sat", rank, (x, y)


def self_test():
    from itertools import product as labelings
    from folded_lift import parity_pairs

    cases = 0
    for n in range(1, 7):
        for labels in labelings(range(3), repeat=n):
            u = sum((v == 1) << j for j, v in enumerate(labels))
            v = sum((v == 2) << j for j, v in enumerate(labels))
            equations = sign_equations(n, u, v)

            def valid(signs):
                return all(
                    sum(
                        c * (-1) ** ((m & signs).bit_count() % 2)
                        for m, c in row.items()
                    )
                    == 0
                    for row in equations
                )

            got = character_solve(equations)
            exists = any(valid(b) for b in range(1 << n))
            if exists != (got is not None) or (got is not None and not valid(got)):
                raise ArithmeticError("character search disagrees with brute force")
            cases += 1
    print(cases, "disjoint labelings agree with direct sign enumeration")
    for p, expected in ((5, (4, 4)), (13, (18, 2)), (17, (22, 0))):
        total = hits = 0
        for seed in range(1 << (p // 2)):
            for s, t in parity_pairs(p, folded(p, seed)):
                one = decide(p, seed, s, t)
                two = decide(p, seed, s, t, walsh=True)
                if (one[0] == "sat") != (two[0] == "sat"):
                    raise ArithmeticError("sign backends disagree on control")
                total += 1
                hits += one[0] == "sat"
        if (total, hits) != expected:
            raise ArithmeticError("unexpected normalized selector totals")
        print(f"length {2 * p}: {total} selector pairs, {hits} admitting signs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int, nargs="?")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--walsh", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        sys.exit(0)
    if args.p is None:
        parser.error("specify p or use --self-test")
    counts = Counter()
    for line in sys.stdin:
        if not line.strip():
            continue
        seed, s, t = line.split()
        seed, s, t = int(seed), int(s, 16), int(t, 16)
        status, dimension, rows = decide(args.p, seed, s, t, args.walsh)
        counts[(status, dimension)] += 1
        print(
            seed,
            hex(s),
            hex(t),
            status,
            dimension,
            *(map(hex, rows) if rows else ()),
            flush=True,
        )
    print("counts", sorted(counts.items(), key=str), file=sys.stderr)
