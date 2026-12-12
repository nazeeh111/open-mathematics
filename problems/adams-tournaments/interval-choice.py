"""A limitation of choosing the single maximizing arc without a size test.

All vertices are present. Each row is an outgoing mask. The first
counter starts each cycle at its minimum and the second evaluates
each simple path between the endpoints via its interior subset.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Assertions are required")
here = Path(__file__).resolve().parent
methods = run_path(str(here / "interval-moves.py"))


def cycle_count(g):
    def visit(u, start, rest):
        result = (g[u] >> start) & 1
        candidates = rest & g[u]
        while candidates:
            b = candidates & -candidates
            result += visit(b.bit_length()-1, start, rest ^ b)
            candidates -= b
        return result
    return sum(visit(i, i, (1 << len(g))-(2 << i)) for i in range(len(g)))


def all_paths(g):
    n = len(g)
    P = [[0]*n for _ in g]
    for start in range(n):
        B = [Counter() for _ in range(1 << n)]
        B[1 << start][start] = 1
        for S in range(1 << n):
            for v, z in B[S].items():
                P[start][v] += z
                for u in range(n):
                    if (g[v] >> u & 1) and not (S >> u & 1):
                        B[S | (1 << u)][u] += z
    return P


def scores(g, chain, t):
    X, p, _ = methods["profile"](g, chain)
    p = {i: Q(s) for i, s in p.items()}
    assert 0 < t and min(p.values()) < t < max(p.values()) and t not in p.values()
    obj = {(i, j): p[i]-p[j]-max(abs(p[i]-t), abs(p[j]-t))/4
           for i in p for j in p if g[i] >> j & 1 and p[i] > p[j]}
    top = max(obj.values())
    E = sorted(e for e, k in obj.items() if k == top)
    print("Chain", *chain, "cut", t, "score", top, "maximizers", E)
    return p, E


def prime(g):
    for S in range(1, (1 << len(g))-1):
        if S & (S-1) and not any(0 < (row & S) < S for i, row in enumerate(g)
                                if not S >> i & 1):
            return False
    return True


def check(g):
    total = cycle_count(g)
    P = all_paths(g)
    chain = (7, 6, 2, 1)
    assert len(chain) == len(methods["longest"](g))
    assert prime(g) and all(min(r) for r in P)
    print("Rows", *g)
    print("Total", total, "prime", prime(g), "strong", all(min(r) for r in P))
    p, E = scores(g, chain, Q(7, 4))
    assert E == [(2, 4)]
    # Separate check of the maximum chain length by degrees.
    for group in combinations(range(len(g)), 5):
        assert len({sum(g[v] >> u & 1 for u in group) for v in group}) < 5
    print("tail head after change")
    for i in range(len(g)):
        for j in range(len(g)):
            if not g[i] >> j & 1:
                continue
            rev = list(g)
            rev[i] ^= 1 << j
            rev[j] ^= 1 << i
            after = cycle_count(rev)
            assert after-total == P[i][j]-1-P[j][i]
            if (i, j) in E:
                assert after == total+1
            print(i, j, after, after-total)


def obstruction():
    g, total, costs = next(run_path(str(here/"dense-cuts.py"))["basins"]())
    p, E = scores(g, (0, 4, 6, 9, 12, 15), Q(3, 4))
    assert E == [(2, 0), (16, 0)]
    print("Saved basin", len(g), "total", total)
    for e in E:
        S = [a for a in costs if methods["covers"](p, e, a)]
        print(*e, "after", total+costs[e], "interval size", len(S),
              "decreasing", sum(costs[a] < 0 for a in S))
    assert costs[E[0]] == 5213 and costs[E[1]] < 0


if __name__ == "__main__":
    check((182, 32, 58, 115, 194, 208, 7, 78))
    obstruction()
