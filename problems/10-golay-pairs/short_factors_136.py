"""Search length 136 through a specified short reciprocal-factor degree."""
import argparse
from collections import Counter
import json
from even_factors import half_choices, product, splits
from golay_support import star
from search116 import regular_masks
from search4p import recover, verify
from signs_mod8 import classify, evaluate, insert, parametrization, positions

N = 136
REGULAR = regular_masks(N)


def descends(mask):
    # A regular selector descends to 68. The period-eight theorem handles
    # the other masks that repeat a block of width eight seventeen times.
    return mask in REGULAR or ((mask ^ (mask >> 8)) & ((1 << (N-8))-1)) == 0


def partition_space(s):
    basis = {1: 3}  # position zero belongs to the chosen part
    for lag in range(1, N):
        starts = s & (s >> lag)
        if not insert(basis, ((starts ^ (starts << lag)) << 1) | (starts.bit_count() % 2)):
            return None
    return parametrization(positions(s), basis)


def search(limit):
    counts = Counter()
    for p, q in splits(N):
        if p.bit_length()-1 > limit:
            continue
        counts["factors"] += 1
        for a in half_choices(p):
            counts["short_assignments"] += 1
            s = product(a, q)
            if descends(s):
                counts["first_descent"] += 1
                continue
            affine = partition_space(s)
            if affine is None:
                counts["no_partition"] += 1
                continue
            counts["feasible_short_assignments"] += 1
            for index in range(1 << (len(affine)-1)):
                v = evaluate(index, affine)
                u = s ^ v
                t = v ^ star(u, N)
                counts["ordered_partitions_tested"] += 1
                if descends(t):
                    counts["second_descent"] += 1
                    continue
                status, value = classify(N, s, t, 12)
                counts[status] += 1
                if status == "unknown":
                    print("unresolved", hex(s), hex(t), value)
                if status == "signs":
                    rows = [[(1-2*((value >> i) & 1)) if mask >> i & 1 else 0
                             for i in range(N)] for mask in (u,v)]
                    pair = recover(rows)
                    verify(pair)
                    print("binary witness", pair)
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-degree", type=int, default=24)
    args = parser.parse_args()
    if not 0 <= args.max_degree <= 67:
        parser.error("expected a degree from zero through 67")
    counts = search(args.max_degree)
    print(json.dumps(dict(counts),sort_keys=True))
    raise SystemExit(bool(counts["unknown"]))
