"""Reconcile full contiguous shards of the two independent odd-fold programs.

python3 audit_folds.py 53 --product path/to/product --cyclic path/to/cyclic
Stdout is the canonical normalized survivor TSV. Counts and its SHA-256 go to stderr.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys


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
    )


def collect(p, paths, reader):
    records = sorted((reader(path) for path in paths), key=lambda row: row[0][1])
    end = 0
    total = [0] * 7
    survivors = []
    for (length, start, stop), pairs, counts in records:
        require(
            length == p and start == end and stop > start, "inconsistent fold interval"
        )
        folds, nonunits, rejected, affine, lifts, failed, exact = counts
        require(
            folds == stop - start == nonunits + rejected + affine, "fold count mismatch"
        )
        require(
            lifts == failed + exact and len(pairs) == exact, "candidate count mismatch"
        )
        require(
            all(start <= seed < stop for seed, _, _ in pairs),
            "candidate belongs to another shard",
        )
        survivors.extend(pairs)
        total = [a + b for a, b in zip(total, counts)]
        end = stop
    require(end == 1 << (p // 2), "incomplete fold interval")
    require(len(survivors) == len(set(survivors)), "duplicate normalized pair")
    return total, sorted(survivors)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("--product", type=Path, required=True)
    parser.add_argument("--cyclic", type=Path, required=True)
    a = parser.parse_args()
    first = collect(a.p, a.product.glob("[0-9]*.jsonl"), read_product)
    second = collect(a.p, a.cyclic.glob("[0-9]*.log"), read_cyclic)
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
