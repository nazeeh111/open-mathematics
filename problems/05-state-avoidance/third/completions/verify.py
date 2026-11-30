#!/usr/bin/env python3
"""Verify survivors and compare two full searches with direct enumeration."""

from collections import defaultdict
from itertools import product
from pathlib import Path
import sys

from cases import PROBLEM, make_cases

sys.path.insert(0, str(PROBLEM / "third/amalgamation"))
from probe import avoidance_distance, images, make_extension


def decode(rows):
    return tuple(tuple(ord(c) - ord("a") for c in row) for row in rows)


def states(mask, n):
    return frozenset(i for i in range(n) if mask & (1 << i))


def fields(line):
    return dict(field.split("=") for field in line.split() if "=" in field)


def check_synchronizing(rows):
    full = frozenset(range(len(rows[0])))
    assert all(sum(1 for _ in images(rows, frozenset((i,)))) == len(full)
               for i in full)
    assert any(len(image) == 1 for image, _ in images(rows, full))


def hard_targets(rows, cutoff):
    """Find the hard-target mask counts using set images and downward closure."""
    n = len(rows[0])
    full = (1 << n) - 1
    avoided = bytearray(full + 1)
    for image, depth in images(rows, frozenset(range(n))):
        if depth >= cutoff:
            break
        mask = sum(1 << i for i in image)
        avoided[full ^ mask] = 1
    for i in range(n):
        bit = 1 << i
        for mask in range(full + 1):
            if not (mask & bit) and avoided[mask | bit]:
                avoided[mask] = 1
    counts = defaultdict(int)
    for mask in range(1, full):
        if not avoided[mask]:
            counts[n - mask.bit_count()] += 1
    return counts


def brute(rows, cutoff, complement_limit):
    n = len(rows[0])
    full = (1 << n) - 1
    targets = defaultdict(int)
    survivors = set()
    for mask in range(1, full):
        target = states(mask, n)
        complement = tuple(sorted(set(range(n)) - target))
        if len(complement) > complement_limit:
            continue
        if avoidance_distance(rows, target) < cutoff:
            continue
        targets[len(complement)] += 1
        for p, *extra in product(range(n), repeat=len(complement) + 1):
            h = [p] * n
            for i, dest in zip(complement, extra):
                h[i] = dest
            h = tuple(h)
            if avoidance_distance((*rows, h), target) >= cutoff:
                survivors.add((mask, h))
    return dict(targets), survivors


def main(path):
    pending = []
    case = None
    cases = {name: (threshold, cap, decode(rows)) for name, threshold, cap, rows in make_cases()}
    actual_cases = set()
    outside = {}
    target_counts = defaultdict(dict)
    verified = defaultdict(set)
    for line in path.read_text().splitlines():
        if line.startswith("survivor "):
            pending.append(fields(line))
        elif line.startswith("case "):
            case = line.split()[1]
            assert case not in actual_cases
            actual_cases.add(case)
            cutoff, cap, old = cases[case]
            n = len(old[0])
            case_fields = fields(line)
            assert (int(case_fields["size"]), int(case_fields["threshold"]),
                    int(case_fields["max_complement"])) == (n, cutoff, cap)
            outside[case] = int(case_fields["outside_slice"])
            check_synchronizing(old)
            for hit in pending:
                target_mask = int(hit["target"])
                target = states(target_mask, n)
                (h,) = decode((hit["h"],))
                assert len(h) == n and all(0 <= i < n for i in h)
                assert len({h[i] for i in target}) == 1
                assert int(hit["threshold"]) == cutoff
                d_base = avoidance_distance(old, target)
                d_augmented = avoidance_distance((*old, h), target)
                assert d_base >= d_augmented >= cutoff
                extension = make_extension(old, h, target, h[min(target)])
                check_synchronizing(extension)
                d_extension = next(depth for image, depth in images(
                    extension, frozenset(range(n + 1))) if n not in image)
                assert d_extension == d_augmented + 1
                verified[case].add((target_mask, h))
                print(case, target_mask, hit["h"], d_base, d_augmented, d_extension,
                      "new-row" if h not in old else "existing-row")
            pending.clear()
        elif line.startswith("complement="):
            count = fields(line)
            complement, targets = int(count["complement"]), int(count["targets"])
            assert int(count["exhausted"]) == targets
            assert int(count["survivors"]) == sum(
                len(cases[case][2][0]) - mask.bit_count() == complement
                for mask, _ in verified[case]
            )
            target_counts[case][complement] = targets
    assert not pending and actual_cases == cases.keys()
    for name, (cutoff, cap, old) in cases.items():
        counts = hard_targets(old, cutoff)
        assert target_counts[name] == {c: count for c, count in counts.items() if c <= cap}
        assert outside[name] == sum(count for c, count in counts.items() if c > cap)
    print("target-coverage", len(cases))
    for name in ("A5", "cerny5", "control6"):
        cutoff, cap, old = cases[name]
        counts, survivors = brute(old, cutoff, cap)
        assert target_counts[name] == counts and verified[name] == survivors
        print("direct-enumeration", name, sum(counts.values()), len(survivors))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
