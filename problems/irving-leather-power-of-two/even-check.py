#!/usr/bin/env python3
"""Boundary examples for the compatible Euler tour reduction. Python 3.10+."""
from itertools import product

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def layer(n, delta):
    return [(i, i ^ delta) for i in range(n) if i < (i ^ delta)]


def legal(n, history):
    """Test actual, unsplit exchanges, starting with woman i at man i."""
    at = list(range(n))
    seen = [{i} for i in range(n)]
    for level in history:
        before = at.copy()
        assert sorted(i for cycle in level for i in cycle) == list(range(n))
        for cycle in level:
            assert len(cycle) % 2 == 0
            for i, j in zip(cycle, cycle[1:] + cycle[:1]):
                at[i] = before[j]
                assert at[i] not in seen[i]
                seen[i].add(at[i])
        assert sorted(at) == list(range(n))


def pairings(E):
    if not E:
        yield []
        return
    for j in range(1, len(E)):
        for rest in pairings(E[1:j] + E[j+1:]):
            yield [(E[0], E[j])] + rest


def connected(cycle, left, right):
    """Test that the component of the split cycle remains connected."""
    start = {cycle[0]}
    while True:
        w = len(start)
        for e in left + right:
            if start.intersection(e):
                start.update(e)
        if len(start) == w:
            return start.issuperset(cycle)


def variants(hard, adjacent, half):
    long, = [e for e in hard if len(e) > 2]
    short = [e for e in hard if len(e) == 2]
    assert sum(i < half for i in long) == len(long)//2
    for pairs in pairings(long):
        if connected(long, short + pairs, adjacent):
            yield short + pairs, all((i < half) != (j < half) for i, j in pairs)


def test_eight():
    first = [(0, 4, 1, 5, 2, 6, 3, 7)]
    rest = [layer(8, t) for t in (1, 2, 1)]
    legal(8, [first] + rest)
    count = failed = accepted = 0
    for pairs, colored in variants(first, rest[0], 4):
        c = sum(i < 4 and j < 4 for i, j in pairs)
        count += 1
        failed += (2*3 + c > 2*3)
        accepted += colored
        assert (c == 0) == colored
    assert (count, failed, accepted) == (48, 32, 16)
    print("eight connected", count, "violations", failed, "compatible", accepted)


def test_sixteen():
    first = [(2, 3), (6, 7), (8, 9), (12, 13), (0, 10, 1, 11, 4, 14, 5, 15)]
    last = [(0, 4), (1, 5), (10, 14), (11, 15), (2, 8, 3, 9, 6, 12, 7, 13)]
    middle = [layer(16, d) for d in (2, 1, 4, 1, 2, 1)]
    legal(16, [first] + middle + [last])
    choices = [[p for p, ok in variants(e, a, 8) if ok]
               for e, a in [(first, middle[0]), (last, middle[-1])]]
    assert list(map(len, choices)) == [16, 16]
    # Enumerate all candidate isolated runs directly on the strands.
    counts = 0
    for left, right in product(*choices):
        word = [left] + middle + [right]
        masks = [[(1 << i) | (1 << j) for i, j in L] for L in word]
        halves = 0
        for i, events in enumerate(masks[:-1]):
            for flags in range(1, 256):
                s = sum(e for bit, e in enumerate(events) if flags >> bit & 1)
                r = flags.bit_count()
                if r > 4:
                    continue
                def inside(h):
                    return sum(e & s == e for e in masks[h]) if 0 <= h < len(word) else 0
                if inside(i-1) == r or inside(i+1) != r:
                    continue
                h = i+2
                while inside(h) == r:
                    h += 1
                c, d = inside(i-1), inside(h)
                assert r*(h-i) + c + d <= r*(2*r-1)
                if s in (255, 65280):
                    assert (i, h, r, c, d) == (1, 7, 4, 2, 2)
                    halves += 1
                counts += 1
        assert halves == 2
    print("sixteen compatible completions", 256, "maximal closed runs tested", counts)


if __name__ == "__main__":
    test_eight()
    test_sixteen()
