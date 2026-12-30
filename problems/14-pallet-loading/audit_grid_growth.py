"""Finite checks for the four-grid paper. Run beside grid_growth and corner_grids."""
from itertools import combinations, product
from random import Random

import corner_grids as solver
from grid_growth import board, eleven, four, guarantee, read


def literal(W, H, a, b, n, grids):
    """Expand every tile of a small witness into unit cells, testing collisions."""
    rows = [0]*H
    tiles = 0
    for x, y, u, v, c, r in grids:
        assert sorted((u, v)) == [a, b]
        for i, j in product(range(c), range(r)):
            start = x+i*u
            mask = ((1 << u)-1) << start
            assert start+u <= W
            for z in range(y+j*v, y+(j+1)*v):
                assert 0 <= z < H and not rows[z] & mask
                rows[z] |= mask
            tiles += 1
    assert tiles == n and sum(row.bit_count() for row in rows) == n*a*b
    return W*H-n*a*b


def independent(W, H, a, b):
    """Enumerate the full corner formula, eliminating one pair with prefix maxima."""
    result = 0
    scanned = 0
    for u, v in ((a, b), (b, a)):
        R, S = W//v, H//v
        cols = [(W-v*x)//u for x in range(R+1)]
        rows = [(H-v*i)//u for i in range(S+1)]
        for x in range(R+1):
            for y in range(R-x+1):
                # Given i+j <= S, maximize F(x)*i+y*G(i), then add F(y)*j+x*G(j).
                best = 0
                scanned += (S+1)*(S+2)//2
                for i in range(S+1):
                    j = S-i
                    best = max(best, cols[x]*i+y*rows[i])
                    result = max(result, best+cols[y]*j+x*rows[j])
    return result, scanned


def compare():
    rng = Random(775)
    tested = 0
    triples = 0
    branches = set()
    for a, b in ((2, 3), (2, 7), (3, 4), (4, 7), (5, 9), (7, 12)):
        p = a*b
        for r, s in product(range(b), repeat=2):
            W = 2*p+r+b*rng.randrange(a)
            H = 2*p+s+b*rng.randrange(a)
            bound, (n, grids) = guarantee(W, H, a, b)
            assert solver.verify(W, H, a, b, n, grids)
            branches.add((r+s > b, bool((W+r-b) % a), bool((H+s-b) % a)))
            best, rows = independent(W, H, a, b)
            assert n <= best <= bound <= n+2*a-3
            assert solver.solve(W, H, a, b)[0] == best
            tested += 1
            triples += rows
    assert len(branches) == 8
    print("guarantee, solver and direct formula", tested, "boards covering", triples, "tuples")


def check_growth():
    rng = Random(1090)
    count = 0
    for a, b in [(2, 5), (3, 7), (5, 8), (6, 11), (7, 15)]:
        p = a*b
        for _ in range(4):
            W, H = (2*p+rng.randrange(p) for _ in range(2))
            upper = guarantee(W, H, a, b)[0]
            for dx, dy in [(1, 0), (0, 1), (1, 1), (1, 2)]:
                series = []
                for t in range(2*a+1):
                    X, Y = W+t*dx*p, H+t*dy*p
                    n, g = solver.solve(X, Y, a, b)
                    assert read(X, Y, a, b, g) == n
                    gap = upper+(X*Y-W*H)//p-n
                    assert 0 <= gap <= 2*a-3
                    series.append(gap)
                    count += 1
                diff = [v-u for u, v in zip(series, series[1:])]
                assert diff == sorted(diff, reverse=True) and diff[-3:] == [0]*3
    print("growth and stabilization", count, "solver calls on 80 rays")


def family():
    count = references = 0
    for a in range(2, 13):
        points = sorted({3, 4, 5, max(3, a-1), max(3, a), a+1, 6*a})
        for P, Q in product(points, repeat=2):
            W, H, _, b = fields = board(a, P, Q)
            n, g = four(a, P, Q)
            assert read(*fields, g) == n
            assert n == W*H//(a*b)-min(2*a-3, min(P, Q)+a-3)
            assert solver.verify(*fields, n, g)
            assert solver.solve(*fields)[0] == n
            assert guarantee(*fields)[1].count <= n
            if min(P, Q) >= 4:
                N, h = eleven(a, P, Q)
                assert read(*fields, h, 11) == N == W*H//(a*b)
                assert W*H-N*a*b == a*a+b
                for pair in combinations(h, 2):
                    assert solver.verify(*fields, 1, pair)
                references += 1
            count += 1
    print("exact family", count, "four-grid maxima,", references, "eleven-grid witnesses")
    tiles = 0
    for a, P, Q in [(2, 4, 4), (3, 4, 4), (3, 4, 5), (4, 4, 4), (5, 4, 5), (5, 5, 4)]:
        fields = board(a, P, Q)
        W, H, _, b = fields
        for n, g in [four(a, P, Q), eleven(a, P, Q), guarantee(*fields)[1]]:
            literal(*fields, n, g)
            tiles += n
        if a <= 3:
            assert independent(*fields)[0] == four(a, P, Q).count
    print("physical unit-cell checks", tiles, "tiles in 18 plans")
    for a in [10**25+1, 1 << 500]:
        for P, Q in [(4, a), (a, a+1)]:
            fields = board(a, P, Q)
            n, g = four(a, P, Q)
            N, h = eleven(a, P, Q)
            assert read(*fields, h, 11)-read(*fields, g) == min(P, Q)+a-3
            assert guarantee(*fields)[1].count >= N-(2*a-3)
    print("large witnesses up to a = 2^500")


def errors():
    fields = board(3, 4, 5)
    good = eleven(3, 4, 5).grids
    bad = [(good, 4), (good+good[:1], 12), ((), 4)]
    for index, value in enumerate([-1, 0.5, True, 1, 0, -1]):
        row = list(good[0])
        row[index] = value
        bad.append(((tuple(row),), 4))
    bad.append((((0, 0, 28, 3, 100, 100),), 4))
    for plan, cap in bad:
        try:
            read(*fields, plan, cap)
        except ValueError:
            continue
        raise AssertionError(plan)
    print("rejected", len(bad), "malformed or over-limit plans")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    errors()
    compare()
    family()
    check_growth()
