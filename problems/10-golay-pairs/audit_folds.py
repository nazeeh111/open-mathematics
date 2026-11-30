"""Reconcile full contiguous shards of the two independent odd-fold programs.

python3 audit_folds.py 53 --product path/to/product --cyclic path/to/cyclic
Stdout is the canonical normalized survivor TSV. Counts and its SHA-256 go to stderr.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

from folded_lift import folded, lift, parity_pairs


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_product(path):
    records = [json.loads(line) for line in path.read_text().splitlines()]
    require(records and records[-1]["type"] == "summary", f"incomplete {path}")
    r = records[-1]
    pairs = []
    for row in records[:-1]:
        require(
            row["type"] == "survivor" and row["p"] == r["p"],
            f"unexpected record in {path}",
        )
        pairs.append((row["seed"], int(row["S"]), int(row["T"])))
    return (
        (r["p"], r["start"], r["end"]),
        pairs,
        (
            r["folds"],
            r["nonunit"],
            r["rejected"],
            r["feasible_folds"],
            r["candidates"],
            r["nonexact"],
            r["exact_survivors"],
        ),
        0,
        0,
    )


def read_cyclic(path):
    counters, pairs = {}, []
    for line in path.read_text().splitlines():
        key, *values = line.split()
        if key == "solution":
            seed, s, t = values
            pairs.append((int(seed), int(s, 16), int(t, 16)))
        elif key == "range":
            require("range" not in counters, f"repeated range in {path}")
            counters["range"] = tuple(map(int, values))
        elif key == "affine_dimension":
            continue
        else:
            require(key not in counters, f"repeated counter in {path}")
            counters[key] = int(values[0])
    require(counters.get("unknown") == 0, f"unhandled fold in {path}")
    return (
        counters["range"],
        pairs,
        tuple(
            counters[key]
            for key in (
                "folds",
                "noninvertible",
                "inconsistent",
                "affine",
                "lifted",
                "rejected",
                "feasible",
            )
        ),
        counters.get("orbit_skipped", 0),
        counters.get("expanded", 0),
    )


def collect(p, paths, reader, orbits=False):
    records = sorted((reader(path) for path in paths), key=lambda row: row[0][1])
    end = 0
    skipped_total = 0
    halfmask = (1 << p) - 1
    seedmask = (1 << (p // 2)) - 1
    total = [0] * 7
    survivors = []
    for (length, start, stop), pairs, counts, skipped, expanded in records:
        require(
            length == p and start == end and stop > start, "inconsistent fold interval"
        )
        folds, nonunits, rejected, affine, lifts, failed, exact = counts
        require(
            folds == stop - start == nonunits + rejected + affine + skipped,
            "fold count mismatch",
        )
        require(
            lifts == failed + exact and len(pairs) == exact + expanded,
            "candidate count mismatch",
        )
        require(
            orbits or (skipped == 0 and expanded == 0), "unexpected symmetry reduction"
        )
        skipped_total += skipped
        for seed, s, t in pairs:
            d = (s ^ (s >> p)) & halfmask
            e = (t ^ (t >> p)) & halfmask
            require(folded(p, seed) == d, "candidate has wrong fold seed")
            origin = (min(d, e) if orbits else d) & seedmask
            require(start <= origin < stop, "candidate belongs to another shard")
        survivors.extend(pairs)
        total = [a + b for a, b in zip(total, counts)]
        end = stop
    require(end == 1 << (p // 2), "incomplete fold interval")
    require(len(survivors) == len(set(survivors)), "duplicate normalized pair")
    if orbits:
        # At odd half-length K is squarefree: D -> z^(p-1)/D on units
        # fixes only D=z^((p-1)/2), the zero seed. Every other unit
        # contributes twice to the unquotiented counts.
        require(total[2] + total[3] == skipped_total + 1, "fold-orbit count mismatch")
        middle = folded(p, 0)
        fixed = lift(p, middle)
        require(fixed is not None, "middle fold must be invertible")
        admissible = int(fixed[0])
        lifts = (1 << fixed[1]) if admissible else 0
        exact = sum(1 for _ in parity_pairs(p, middle))
        for i, subtract in enumerate(
            (1 - admissible, admissible, lifts, lifts - exact, exact), 2
        ):
            total[i] = 2 * total[i] - subtract
        require(total[-1] == len(survivors), "expanded survivor count mismatch")
        pool = {(s, t) for _, s, t in survivors}
        require(all((t, s) in pool for s, t in pool), "missing reciprocal survivor")
    return total, sorted(survivors)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("--product", type=Path, required=True)
    parser.add_argument("--cyclic", type=Path, required=True)
    parser.add_argument(
        "--orbits",
        action="store_true",
        help="cyclic engine retained the smaller reciprocal fold",
    )
    a = parser.parse_args()
    first = collect(a.p, a.product.glob("[0-9]*.jsonl"), read_product)
    second = collect(a.p, a.cyclic.glob("[0-9]*.log"), read_cyclic, a.orbits)
    require(first == second, "independent runs differ")
    total, pairs = first
    content = "".join(f"{seed}\t{s:#x}\t{t:#x}\n" for seed, s, t in pairs)
    print(content, end="")
    keys = (
        "folds",
        "nonunits",
        "inconsistent",
        "affine",
        "lifts",
        "failed",
        "survivors",
    )
    print(json.dumps(dict(zip(keys, total)), sort_keys=True), file=sys.stderr)
    print("TSV SHA-256", sha256(content.encode()).hexdigest(), file=sys.stderr)
