#!/usr/bin/env python3
"""Independent checks for the order-16 swap bound. Standard Python 3.10+."""
from hashlib import sha256
from itertools import permutations
from math import comb
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

ROOT = Path(__file__).resolve().parent
LIMIT = [195472, 958848, 2001120, 2316864, 1625736, 707808, 186888, 27408, 1713]


def canonical():
    """Generate strict lists, visit every ideal and test every outcome directly."""
    n = 16
    people = range(n)
    men = [tuple(i ^ t for t in people) for i in people]
    women = [tuple(j ^ t for t in reversed(people)) for j in people]
    for lists in (men, women):
        assert all(sorted(row) == list(people) for row in lists)
    # Both masks use bit n*i+j for the prospective pair (i,j).
    ask = [[sum(1 << (n*i + k) for k in men[i][:men[i].index(j)])
            for j in people] for i in people]
    accept = [[sum(1 << (n*k + j) for k in women[j][:women[j].index(i)])
               for j in people] for i in people]
    events = [[]]
    for t in range(1, n):
        delta = t ^ (t-1)
        pairs = [(i, i ^ delta) for i in people if i < (i ^ delta)]
        assert sorted(k for pair in pairs for k in pair) == list(people)
        assert all(men[i][t] == men[j][t-1] and men[j][t] == men[i][t-1]
                   for i, j in pairs)
        events.append(pairs)

    histogram = [0]*9
    seen = set()
    rank = [0]*n

    def visit(t):
        # Stopping here is the unique completion with no further swaps.
        mu = bytes(men[i][r] for i, r in enumerate(rank))
        assert len(set(mu)) == n and mu not in seen
        seen.add(mu)
        left = right = peaks = 0
        for i, j in enumerate(mu):
            left |= ask[i][j]
            right |= accept[i][j]
            r = rank[i]
            if r:
                h = i ^ r ^ (r-1)
                peaks += (i < h and rank[h] == r)
        assert not (left & right), "blocking pair"
        histogram[peaks] += 1
        if t == n:
            return
        choices = [(i, j) for i, j in events[t] if rank[i] == rank[j] == t-1]
        for mask in range(1, 1 << len(choices)):
            selected = [pair for b, pair in enumerate(choices) if mask >> b & 1]
            for i, j in selected:
                rank[i] = rank[j] = t
            visit(t+1)
            for i, j in selected:
                rank[i] = rank[j] = t-1

    visit(1)
    shifted = [sum(comb(j, i)*c for j, c in enumerate(histogram)) for i in range(9)]
    assert shifted == LIMIT and len(seen) == LIMIT[0]
    print("distinct stable bijections", len(seen))
    print("sha256 sorted concatenated 16-byte permutations", sha256(b"".join(sorted(seen))).hexdigest())
    print("maximal events", *histogram)
    print("shift", *shifted)


def align(n):
    """Test the central identifications in both equality steps."""
    a = {1: 1, 2: 2, 4: 10, 8: 268}

    def f(width, mask):
        if mask == (1 << width)-1:
            return a[width]
        if width == 1:
            return 1
        h = width//2
        return f(h, mask & ((1 << h)-1)) * f(h, mask >> h)

    full = (1 << n)-1
    F = [f(n, mask) for mask in range(full+1)]
    H = [c*F[full ^ mask] for mask, c in enumerate(F)]
    expected = sum(c*c for c in H)
    count = second = 0
    for perm in permutations(range(n)):
        tree = all((perm[i] ^ perm[j]).bit_length() == (i ^ j).bit_length()
                   for i in range(n) for j in range(i))
        ren = [0]
        for j in perm:
            ren += [m | (1 << j) for m in ren]
        total = sum((F[full ^ m]*F[v])**2 for m, v in enumerate(ren))
        assert total <= expected and (total == expected) == tree
        assert all(H[m] == H[v] for m, v in enumerate(ren)) == tree
        if tree:
            count += 1
        else:
            second = max(second, total)
    assert (expected, second, count) == {4: (268, 250, 8), 8: (195472, 190648, 128)}[n]
    print("alignment", n, "maximum", expected, "runner-up", second, "automorphisms", count)


def tables():
    def parse(filename):
        lines = (ROOT / filename).read_text().splitlines()
        assert lines[0] == "maps 6202" and lines[8].startswith("layers ")
        rows = [list(map(int, s.split())) for s in lines[9:23]]
        assert [r[0] for r in rows] == list(range(2, 16))
        assert lines[23] == "equality candidates in reverse order"
        trace = lines[24:]
        assert [int(s.split()[0]) for s in trace] == list(range(15, 1, -1))
        return rows, trace

    poly, path = parse("swap-rounds.txt")
    audit, again = parse("swap-audit.txt")
    assert path == again
    assert poly[-1][4:] == LIMIT
    for p, q in zip(poly, audit):
        assert len(p) == 13 and len(q) == 5
        assert p[:2] == q[:2] and p[4] == q[4]
        assert p[2] <= q[2] and p[3] <= q[3]
        assert all(x <= y for x, y in zip(p[4:], LIMIT))
        assert p[0] == 15 or p[4] < LIMIT[0]
    for line in path:
        t = int(line.split()[0])
        if t in (3, 7, 11, 15):
            assert "type 0 [3/0,3/0,3/0,3/0]" in line
        if t in (7, 15):
            assert "7/0" in line
    print("transfer tables agree at x=1 and have the same equality trace")
    print("extensions", sum(r[3] for r in poly), sum(r[3] for r in audit))


if __name__ == "__main__":
    canonical()
    align(4)
    align(8)
    tables()
