"""Compare individual fold classifications, dimensions and solutions to bigint Python."""
import argparse
import random
import subprocess
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from folded_lift import folded, lift, parity_pairs


def evaluate(binary, start, end, orbit=False):
    cmd = [str(binary), str(start), str(end), "--trace", "--emit"]
    if orbit:
        cmd.append("--orbits")
    lines = subprocess.check_output(cmd, text=True).splitlines()
    by_seed, pairs = {}, []
    for line in lines:
        tag, *v = line.split()
        if tag == "fold":
            by_seed[int(v[0])] = tuple(v[1:])
        if tag == "solution":
            pairs.append((int(v[0]), int(v[1], 16), int(v[2], 16)))
    if len(set(pairs)) != len(pairs):
        raise AssertionError("duplicate output from one interval")
    return by_seed, set(pairs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve()
    ranges = [(0, 64), (0x7ffffff8, 0x80000008), (0xfffffff0, 1 << 32),
              (0x55555550, 0x55555560), (0xaaaaaaaa, 0xaaaaaaae)]
    rng = random.Random(650130)
    ranges.extend((n, n + 1) for n in rng.sample(range(1 << 32), 192))
    counts = Counter()
    raw_hits = set()
    peer_seeds = set()
    for lo, hi in ranges:
        got, pairs = evaluate(binary, lo, hi)
        expected = set()
        for seed in range(lo, hi):
            d = folded(65, seed)
            state = lift(65, d)
            kind = ("nonunit",) if state is None else (
                "affine" if state[0] else "inconsistent", str(state[1]))
            if got[seed] != kind:
                raise AssertionError((seed, got[seed], kind))
            counts[kind[0]] += 1
            for s, t in parity_pairs(65, d):
                expected.add((seed, s, t))
                peer_seeds.add((t ^ (t >> 65)) & 0xffffffff)
        if pairs != expected:
            raise AssertionError((lo, hi, pairs ^ expected))
        raw_hits.update(pairs)
    # Add the partner folds of every actual solution so that orbit-expansion
    # of this solution-bearing subset is compared against the raw orientation.
    seeds = {seed for seed, _, _ in raw_hits} | peer_seeds
    orbit_hits, all_raw = set(), set()
    for seed in seeds:
        all_raw.update(evaluate(binary, seed, seed + 1)[1])
        orbit_hits.update(evaluate(binary, seed, seed + 1, orbit=True)[1])
    if orbit_hits != all_raw or not raw_hits or not counts["nonunit"]:
        raise AssertionError("orbit reconstruction or test coverage failed")
    print("individual folds", sum(counts.values()), dict(sorted(counts.items())))
    print("exact raw pairs in test intervals", len(raw_hits))
    print("pairs after adding partner folds", len(orbit_hits))


if __name__ == "__main__":
    main()
