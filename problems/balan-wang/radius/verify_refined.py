"""Replay both channel brackets and the Euclidean lower/upper tests for each new array."""

import argparse
import json
import sys
from itertools import combinations
from math import comb
from pathlib import Path

import channels
import check_channel

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent / "design"))
import certify


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def verify_class(before, after):
    """Check all minor signs up to simultaneous reversal and count retained blocks."""
    n, m = len(before), len(before[0])
    check(len(after) == n and len(after[0]) == m, "changed dimensions")
    a = channels.ordered_minors(before, m)
    b = channels.ordered_minors(after, m)
    check(
        len({(a[i] > 0) == (b[i] > 0) for i in a}) == 1, "different determinant signs"
    )
    return sum(
        channels.sign_corner(B, b, n) is not None for B in combinations(range(n), m)
    )


def verify(m):
    source = json.loads((BASE / "sources.json").read_text())[str(m)]
    rec = json.loads((BASE / "refined" / f"m{m}.json").read_text())
    init = rec["search"]
    old = {"rows": init["start_rows"], "channel": source["channel"]}
    check(
        init["version"] == 2 and init["steps"] == 100 and init["rounds"] == 6,
        "search budget",
    )
    check(
        len(old["rows"]) == len(rec["rows"]) == 2 * m - 1 and len(old["rows"][0]) == m,
        "dimensions",
    )
    stem = f"m{m}-refined" if m in (5, 8) else f"m{m}"
    key = f"certificates/frames/{stem}.json"
    check(source["path"] == key, "source path")
    frame = BASE.parent / key
    if frame.exists():
        check(json.loads(frame.read_text())["rows"] == old["rows"], "source directions")
    for x in old, rec:
        print(check_channel.verify(x), flush=True)
    k = verify_class(old["rows"], rec["rows"])
    for x in old, rec:
        c = x["channel"]
        check(
            c["blocks"] == comb(2 * m - 1, m)
            and c["tested_blocks"] == c["tested_corners"] == k
            and c["hi"] == c["lo"] + 1,
            "channel counts or width",
        )
    print(k, "retained corners and matching determinant signs", flush=True)
    check(rec["hi"] == rec["lo"] + 1 and rec["den"] == 10**12, "Euclidean width")
    check(
        rec["channel"]["den"] == old["channel"]["den"] == 10**12
        and rec["channel"]["lo"] >= old["channel"]["hi"],
        "improvement",
    )
    print(certify.verify(rec), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("dimensions", type=int, nargs="*")
    for m in p.parse_args().dimensions or range(5, 11):
        if m not in range(5, 11):
            p.error("choose one or more dimensions 5,...,10")
        verify(m)
