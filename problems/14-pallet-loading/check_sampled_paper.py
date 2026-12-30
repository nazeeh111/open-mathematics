"""Finite verifications accompanying Sampling a pallet packing.

Read the fractional witness directly from the single TeX source. The
remaining checks use only rational arithmetic and enumerated fitting sums.
The manuscript gives the general proofs.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import ceil, floor
from pathlib import Path


def fractional(source):
    records = source.split("% Fractional certificate for the 109 by 109 board.", 1)[1]
    rows = records.split("% End fractional certificate.", 1)[0].splitlines()[1:]
    assert len(rows) == 461 and all(row.startswith("% ") for row in rows)
    B = int(rows[0][2:])
    assert B == 12907397496
    weights = defaultdict(int)
    totals = {7: 0, 12: 0}
    places = set()
    for row in rows[1:]:
        x, y, d, m = map(int, row[2:].split())
        assert d in totals and m > 0 and 0 <= 2*x < 109-d and 0 <= 2*y < 90+d
        totals[d] += 4*m
        for i in (x, 109-d-x):
            for j in (y, 90+d-y):
                assert (i, j, d) not in places
                places.add((i, j, d))
                for a in range(i, i+d):
                    for b in range(j, j+19-d):
                        weights[a, b] += m
    assert len(places) == 1840 and totals == {7: 73*B, 12: 68*B}
    assert max(weights.values()) == B and sum(v == B for v in weights.values()) == 11159
    print("Fractional certificate: 1840 positions, masses 68 and 73, 11159 tight cells.")


def support(lines, r):
    return max(a+b*r for a, b in lines)


def wall(W, u, v, expected):
    lines = [((W-j*v)//u, j) for j in range(W//v+1)]
    assert set(expected) <= set(lines)
    bends = {F(0)}
    for (i, j), (h, r) in combinations(lines, 2):
        z = F(i-h, r-j)
        assert support(lines, z) == support(expected, z)
        if support(lines, z) == i+j*z:
            bends.add(z)
    assert max(b for a, b in expected) == W//v
    return sorted(bends)

def tables(W, H, u, v, K, J, X, Y, systems, old=None):
    """Verify D_Q=d, D_(Q+1)=e with growth P, and the conjugate C.

    A system is a half-line or interval of x-axis scales, with its own pair
    of heights. The caller supplies contiguous systems starting at zero.
    """
    P, Q = W//u, H//u
    xs, ys = wall(W, u, v, X), wall(H, u, v, Y)
    assert K <= (W//v)*Q and J <= (H//v)*P
    assert systems[0][0] == 0 and systems[-1][1] is None
    for left, right in zip(systems, systems[1:]):
        assert left[1] == right[0]
    for lo, hi, d, e in systems:
        assert d >= 0 and e >= d+P
        for w in ys + [min(F(Q+1-i, j) for i, j in Y if j)]:
            r = support(Y, w)-Q
            assert d+(e-d)*min(r, 1)+P*max(0, r-1) >= J*w
        endpoints = [lo] if hi is None else [lo, hi]
        for z in xs+endpoints:
            if lo <= z and (hi is None or z <= hi):
                x = support(X, z)
                assert min(Q*x-d, (Q+1)*x-e) >= K*z
    if old:
        a, b, c, f = old
        assert (u-W%u)*a+W%u*b >= K*v and (u-H%u)*c+H%u*f >= J*v
        for p, C in enumerate((a, b), P):
            assert all(C + J*w <= p*support(Y, w) for w in ys)
            for q, D in enumerate((c, f), Q):
                assert all(D + K*z <= q*support(X, z) for z in xs)
                assert C+D <= p*q

def examples():
    X = [(19, 0), (4, 10), (0, 12)]
    Y = [(10, 0), (9, 1), (1, 6)]
    swap = lambda wall: [(j, i) for i, j in wall]
    tables(214, 116, 11, 17, 104, 28, X, Y,
           [(0, F(17, 10), 33, 53), (F(17, 10), None, 32, 54)],
           (156, 167, 32, 53))
    tables(214, 116, 17, 11, 28, 104, swap(X), swap(Y), [(0, None, 57, 70)],
           (14, 21, 57, 70))
    tables(214, 116, 11, 17, 102, 30, X, Y, [(0, None, 36, 56)])
    Z = [(10, 0), (2, 3)]
    T = [(12, 0), (7, 2), (1, 4)]
    tables(30, 37, 3, 8, 28, 18, Z, T, [(0, None, 45, 55)])
    tables(30, 37, 8, 3, 18, 28, swap(Z), swap(T), [(0, None, 8, 12)])
    L = [(15, 0), (12, 2), (7, 5), (0, 9)]
    # The integer constraint fails at unit 7. A scaled real witness and
    # original integer peaks are checked separately.
    for u, v, k, l, old, c, d, lines in [
        (7, 12, 68, 73, (108, 123, 116, 132), F(325, 3), F(350, 3), L),
        (12, 7, 73, 68, (42, 51, 39, 48), F(42), F(39), swap(L))
    ]:
        P, r = divmod(109, u)
        bends = wall(109, u, v, lines)
        assert c + d == P*P
        for i, count in enumerate([k, l]):
            start, end = old[2*i:2*i+2]
            assert (u-r)*start+r*end >= count*v
            for z in bends:
                assert (c, d)[i] + P*(support(lines, z)-P) >= count*z
                for p, height in enumerate([start, end], P):
                    assert height + (l, k)[i]*z <= p*support(lines, z)
        for i in [0, 1]:
            for j in [0, 1]:
                assert old[i]+old[2+j] <= (P+i)*(P+j)
    print("All wall functions, example tables and separate-scale witnesses passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    fractional(Path(__file__).with_name("sampled-scales.tex").read_text())
    examples()
