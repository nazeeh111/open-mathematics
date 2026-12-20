#!/usr/bin/env python3
"""Check the recursive round permutations and the concrete first five counts."""
from hashlib import sha256
from itertools import permutations
from pathlib import Path


def block(k):
    if k == 0:
        return [[0]]
    p = block(k-1)
    m = len(p)
    return [[a[i % m] + m*(i//m) for i in range(2*m)] for a in p] + [
        [a[p[-1][i % m]] + m*(1-i//m) for i in range(2*m)] for a in p]


def check(k, expected):
    q = block(k)  # each round sends a woman to a man
    n = 1 << k
    names = list(range(n))
    gray = [i ^ (i >> 1) for i in names]
    assert sorted(gray) == names
    assert all(q[t][gray[i]] == gray[i ^ t] for t in names for i in names)
    for table in (q, zip(*q)):
        assert all(sorted(row) == names for row in table)
    # Rank matrices. Each preferred pair is stored as one bit.
    M = [[next(t for t in names if q[t][w] == i) for w in names] for i in names]
    W = [[n-1-M[i][w] for i in names] for w in names]
    assert all(sorted(row) == names for row in M+W)
    left = [[sum(1 << (n*i+v) for v in names if M[i][v] < M[i][w])
             for w in names] for i in names]
    right = [[sum(1 << (n*j+w) for j in names if W[w][j] < W[w][i])
              for i in names] for w in names]

    def stable(mu):
        return not (sum(left[i][w] for i, w in enumerate(mu)) &
                    sum(right[w][i] for i, w in enumerate(mu)))

    if n <= 8:
        stable_set = {bytes(mu) for mu in permutations(names) if stable(mu)}
    else:
        # Construct every one of the three interval products, including overlaps.
        parts = []
        for a in (0, n//4, n//2):
            # Components of men joined in this half-interval of rounds.
            group = {0}
            while True:
                updated = {q[t][q[t-1].index(i)] for i in group
                           for t in range(a+1, a+n//2)} | group
                if updated == group:
                    break
                group = updated
            assert len(group) == n//2
            pairs = []
            for row in [sorted(group), sorted(set(names)-group)]:
                cols = [w for w in names if q[a][w] in row]
                assert all((q[t][w] in row) == (w in cols)
                           for t in range(a, a+n//2) for w in names)
                partial = []
                for assignment in permutations(cols):
                    mu = dict(zip(row, assignment))
                    if not any(M[i][mu[j]] < M[i][mu[i]] and W[mu[j]][i] < W[mu[j]][j]
                               for i in row for j in row):
                        partial.append(mu)
                assert len(partial) == 268
                pairs.append(partial)
            interval = {bytes(mu[i] for i in names) for x in pairs[0] for y in pairs[1]
                        for mu in [x | y]}
            assert len(interval) == 268**2
            parts.append(interval)
        assert [len(parts[i] & parts[j]) for i, j in [(0, 1), (0, 2), (1, 2)]] == [10**4, 0, 10**4]
        stable_set = set.union(*parts)
        assert all(len(set(mu)) == n and stable(mu) for mu in stable_set)
    assert len(stable_set) == expected
    digest = sha256(b"".join(sorted(stable_set))).hexdigest()
    if n == 16:
        # Check the existing XOR list hash after recoding both shores.
        gray_inv = bytes(gray.index(i) for i in names)
        new = sorted(bytes(gray_inv[mu[i]] for i in gray) for mu in stable_set)
        h = sha256(b"".join(new)).hexdigest()
        assert h in (Path(__file__).parent/"rounds-check.txt").read_text()
    print(k, n, expected, digest)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for k, expected in enumerate([1, 2, 10, 268, 195472]):
        check(k, expected)
