"""Verify a complete bounded short-factor transcript and solve remaining signs."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from even_factors import factors_squarefree, gcd, product, quotient, remainder, splits
from fold_signs import character_solve, sign_equations
from golay_support import star
from search4p import encode, recover, verify
from short_factors_136 import descends
from signs_mod8 import classify

N = 136
J = (1 << N) - 1
ATOMS = [3, *factors_squarefree((1 << 17) - 1)]
KEYS = (
    "enumerated", "nonprimitive", "first_descent", "no_partition", "feasible",
    "partitions", "second_descent", "pending_signs",
)


def v1(x):
    val = 0
    while x.bit_count() % 2 == 0:
        x = quotient(x, 3)
        val += 1
    return val


def primitive_count(p):
    atoms = [a for a in ATOMS if remainder(p, a) == 0]
    total = 0
    for count in range(len(atoms) + 1):
        for subset in combinations(atoms, count):
            factor = p
            for a in subset:
                factor = quotient(factor, a)
            if factor.bit_count() % 2 == 0:
                total += (-1) ** count * (1 << ((factor.bit_length() - 1) // 2))
    return total


def seed_factor(p, seed):
    d = p.bit_length() - 1
    half = d // 2
    a = 1 | (((p >> (half + 1)) << (half + 1)) ^ (1 << d))
    gray = seed ^ (seed >> 1)
    for i in range(1, half + 1):
        if (gray >> (i - 1)) & 1:
            a ^= (1 << i) | (1 << (d - i))
    return a


def audit(paths, max_degree):
    expected = {
        p: q for p, q in splits(N)
        if p.bit_length() - 1 <= max_degree and v1(q) in (3, 5, 6)
    }
    summaries, all_pairs = {}, set()
    candidate_keys = set()
    totals, sign_totals = Counter(), Counter()
    for path in paths:
        local_count = Counter()
        for line in path.read_text().splitlines():
            kind, *parts = line.split()
            if kind == "summary":
                degree, p, low, high, *stats, seconds = parts
                p = int(p, 16)
                d, lo, hi = int(degree), int(low), int(high)
                counts = dict(zip(KEYS, map(int, stats), strict=True))
                assert p in expected and d == p.bit_length() - 1
                assert 0 <= lo < hi <= 1 << (d // 2)
                assert counts["enumerated"] == hi - lo
                assert counts["enumerated"] == sum(counts[key] for key in (
                    "nonprimitive", "first_descent", "no_partition", "feasible"))
                assert counts["partitions"] == counts["second_descent"] + counts["pending_signs"]
                assert sum(amount for (factor, seed), amount in local_count.items()
                           if factor == p and lo <= seed < hi) == counts["pending_signs"]
                for k in [key for key in local_count if key[0] == p and lo <= key[1] < hi]:
                    del local_count[k]
                summaries.setdefault(p, []).append((lo, hi, counts["nonprimitive"]))
                totals.update(counts)
                continue
            assert kind == "pair"
            p, seed, s, t = int(parts[0], 16), int(parts[1]), int(parts[2], 16), int(parts[3], 16)
            row = (p, seed, s, t)
            assert row not in all_pairs and (s, t) not in candidate_keys
            all_pairs.add(row)
            candidate_keys.add((s, t))
            local_count[p, seed] += 1
            assert 0 <= seed < 1 << ((p.bit_length() - 1) // 2)
            a = seed_factor(p, seed)
            assert gcd(a, p) == 1 and product(a, expected[p]) == s
            assert s & 1 and t & 1 and s ^ star(s, N) == t ^ star(t, N) == J
            assert not descends(s) and not descends(t) and product(s, t) == product(J, s & t)
            status, data = classify(N, s, t, 12)
            if status == "unknown":
                witness = character_solve(sign_equations(N, s & ~t, s & t))
                status, data = ("walsh_unsat", 0) if witness is None else ("signs", witness)
            if status == "signs":
                rows = recover([[(1 - 2 * ((data >> i) & 1)) if mask >> i & 1 else 0
                                 for i in range(N)] for mask in (s & ~t, s & t)])
                verify(rows)
                x, y = encode(rows)
                assert J ^ x ^ y == s and J ^ x ^ star(y, N) == t
                print("witness", hex(x), hex(y), flush=True)
            assert status in {"parity", "mod8", "exact", "walsh_unsat", "signs"}
            sign_totals[status] += 1
        assert not local_count, "pair record has no interval summary"

    assert expected.keys() == summaries.keys()
    for p, intervals in summaries.items():
        end = 0
        for lo, hi, _ in sorted(intervals):
            assert lo == end
            end = hi
        assert end == 1 << ((p.bit_length() - 1) // 2)
        assert end - sum(row[2] for row in intervals) == primitive_count(p)
    assert totals["pending_signs"] == len(all_pairs) == sum(sign_totals.values())
    print(json.dumps({
        "max_degree": max_degree, "factors": len(expected), "counts": totals, "sign_counts": sign_totals,
    }, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("max_degree", type=int)
    parser.add_argument("logs", type=Path, nargs="+")
    args = parser.parse_args()
    audit(args.logs, args.max_degree)
