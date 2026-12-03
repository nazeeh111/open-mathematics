"""Replay every unresolved finite adjacent comparison through horizon 16."""

import gzip
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from search import decimal_outward, replay

CUTOFF = 16
ARCHIVE = Path(__file__).with_name("certificates.json.gz")


def classification(k, t):
    if k == 1:
        return "single unit"
    if t <= k + 2:
        return "near capacity"
    if k == 2 and t <= 6:
        return "ordered-cut bounds"
    return "archive"


def required_pairs():
    return [
        (k, t)
        for t in range(1, CUTOFF + 1)
        for k in range(1, t + 1)
        if classification(k, t) == "archive"
    ]


def required_games():
    return sorted(
        {(k, n) for k, t in required_pairs() for n in (t, t + 1)}
    )


def main():
    with gzip.open(ARCHIVE, "rt", encoding="utf-8") as stream:
        certificates = json.load(stream)
    pairs = required_pairs()
    games = required_games()
    keys = [(entry["k"], entry["n"]) for entry in certificates]
    if sorted(keys) != games:
        raise ValueError("archive must contain exactly the required horizon games")

    intervals = {}
    for entry in certificates:
        k, n, lower, upper = replay(entry)
        intervals[k, n] = lower, upper

    failures = []
    best_gap = None
    for k, t in pairs:
        short_lower, short_upper = intervals[k, t]
        long_lower, long_upper = intervals[k, t + 1]
        if long_lower > short_upper:
            failures.append(("strict violation", k, t, long_lower - short_upper))
        elif short_lower <= long_upper:
            failures.append(("overlap", k, t, long_upper - short_lower))
        else:
            gap = short_lower - long_upper
            if best_gap is None or gap < best_gap[0]:
                best_gap = gap, k, t

    for status, k, t, gap in failures:
        print(f"{status}: k={k}, horizons {t}->{t + 1}, width {decimal_outward(gap, digits=12)}")
    if failures:
        raise SystemExit("The archive does not certify the complete triangle.")

    prior = {}
    for t in range(1, CUTOFF + 1):
        for k in range(1, t + 1):
            kind = classification(k, t)
            if kind != "archive":
                prior[kind] = prior.get(kind, 0) + 1
    print(f"Exact replay certified {len(pairs)} adjacent pairs from {len(games)} games.")
    print(f"Previous theorems cover {sum(prior.values())} additional pairs: {prior}.")
    gap, k, t = best_gap
    print(f"Minimum archived decrease at least {decimal_outward(gap, digits=12)} "
          f"at k={k}, horizons {t}->{t + 1}.")


if __name__ == "__main__":
    main()
