#!/usr/bin/env python3
"""Check overlap of two heavy prefixes in opposite directions."""
from functools import cache
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions.")


def score(t):
    # Drop any intervening events. This can only raise the prefix score.
    used = value = 0
    for mask in t:
        used |= mask
        value += 8-used.bit_count()
    return value


@cache
def columns(t):
    # Include zero columns, since the seven labels may be renamed separately.
    return tuple(sorted(sum(1 << j for j, mask in enumerate(t) if mask >> i & 1)
                        for i in range(7)))


def read(path):
    data = path.read_text().splitlines()
    assert data[-1] == "all prefix inequalities passed"
    summary = [line.split() for line in data if line.startswith("q ")]
    assert [[int(row[1]), int(row[3])] for row in summary] == [
        [7, 27], [8, 44], [9, 67], [10, 98]]
    lines = [tuple(map(int, line.split()[1:])) for line in data if line.startswith("trace ")]
    assert len(lines) == len(set(lines)) == int(summary[1][-1]) == 728
    for word in lines:
        assert all(0 < a < 128 and a.bit_count() >= 2 for a in word)
        assert all(a & b for a, b in zip(word, word[1:]))
        assert score(word) >= 43
    return lines


def check(traces):
    heavy = [t for t in traces if score(t) >= 44]
    assert len(heavy) == 12
    attempts = matches = 0
    for p in heavy:
        for r in traces:
            h = max(len(p), len(r))
            # The combined chain has length L. At least h terms
            # lie in one prefix on at most seven couples.
            for length in range(h, min(28, 43-h)+1):
                overlap = len(p)+len(r)-length
                assert 1 <= overlap <= min(len(p), len(r))
                attempts += 1
                if columns(p[-overlap:]) == columns(r[-overlap:][::-1]):
                    matches += 1
    print("prefixes", len(traces), "potentially heavy", len(heavy))
    print("comparisons", attempts, "consistent overlaps", matches)
    assert attempts and not matches


if __name__ == "__main__":
    check(read(Path(__file__).with_name("chain-width.txt")))
