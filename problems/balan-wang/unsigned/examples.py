"""Recreate exact table examples and their scores. Existing records are checked."""

from pathlib import Path
import argparse
import json
import random
from fractions import Fraction as Q
from blocks import bracket, verify
from lift import certify, lift, need, write_once
from table import make

BASE = Path(__file__).resolve().parent


def random_rows(n, seed):
    gen = random.Random(seed)
    return [[gen.randrange(-(10**6), 10**6 + 1) for _ in range(n)] for _ in range(n)]


def comparison(n, folder=BASE):
    obj = json.loads((folder / f"flags/n{n}.json").read_text())
    need(obj["rank"] == "flag" and len(obj["rows"]) == n, "flag")
    verify(obj)
    den = 10**12
    trials = []
    for trial in range(9):
        z = bracket(random_rows(n, 716000 + 100 * n + trial), "flag", den)
        verify(z)
        trials.append(z["lo"])
    z = bracket([[i**j for j in range(n)] for i in range(n)], "flag", den)
    verify(z)
    opt = obj["lo"]
    need(obj["den"] == den and opt > max(z["hi"], sorted(trials)[4] + 1), "comparison")
    return [n, opt, z["lo"], sorted(trials)[4], max(trials)]


def source(key, folder):
    if key.startswith("flag"):
        n = int(key[4:])
        return json.loads((folder / f"flags/n{n}.json").read_text())["rows"], "flag"
    m = int(key[5:])
    name = "m5-refined" if m == 5 else f"m{m}"
    return json.loads((folder.parent / f"certificates/frames/{name}.json").read_text())[
        "rows"
    ], m


def build(key, bits, folder=BASE):
    rows, rank = source(key, folder)
    obj = make(rows, rank, bits)
    summary = certify(obj)[-1]
    need(
        Q(summary["error"]) > 0, "the rounded example must exercise a nonzero residual"
    )
    x = lift(obj)
    z = bracket(x["rows"], rank)
    count = verify(z)
    need(Q(z["lo"], z["den"]) >= Q(summary["floor"]), "tested guarantee")
    return obj, z, count


cases = {
    "block4": 19,
    "block5": 23,
    "block6": 24,
    "flag5": 32,
    "flag6": 37,
    "flag7": 42,
}


def run(out=BASE):
    for k, b in cases.items():
        p, z, count = build(k, b)
        summary = certify(p)[-1]
        print(
            k,
            b,
            count,
            z["lo"],
            "tests",
            summary["test_count"],
            "fraction of tolerance",
            round(float(Q(summary["tolerance_used"])), 6),
            flush=True,
        )
        write_once(out / f"tables/{k}.json", p)
        write_once(out / f"lifts/{k}.json", z)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, default=BASE)
    p.add_argument("--benchmark", action="store_true")
    args = p.parse_args()
    if args.benchmark:
        print(
            "n optimized Vandermonde median-random best-random (10^-12 lower endpoints)"
        )
        for n in range(3, 11):
            print(*comparison(n), flush=True)
    else:
        run(args.output)
