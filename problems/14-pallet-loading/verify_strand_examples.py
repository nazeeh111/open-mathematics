"""Independent line, cell, and arithmetic tests for the assigned manuscript."""

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from collections import Counter
from itertools import product
from math import gcd

import exchange_strands as ex
import movable_strands as mv
import short_strands as ss
from phase_strands import Layout
from waste_kernel import Grid, Instance

stats = Counter()


def tiles(z, L):
    W, H, a, b, n = z
    assert sum(c * r for x, y, s, t, c, r in L.grids) == n
    for x, y, w, h, c, r in L.grids:
        assert (
            min(c, r) > 0 and (w, h) in [(a, b), (b, a)] and x + c * w <= W and y + r * h <= H
        )
        for j, i in product(range(r), range(c)):
            yield (x + i * w, y + j * h, w, h)


def paint(z, L):
    W, H, a, b, n = z
    arr = [0] * H
    use = 0
    for x, y, w, h in list(tiles(z, L)) + list(L.vacancies):
        assert 0 <= x < x + w <= W and 0 <= y < y + h <= H
        area = ((1 << w) - 1) << x
        for i in range(y, y + h):
            assert not (arr[i] & area)
            arr[i] |= area
        use += w * h
    assert use == W * H and all(a == (1 << W) - 1 for a in arr)
    stats["individual tile placements"] += n


def direct(W, a, b):
    H = a + b
    board = [((1 << (3 if y < b else 0)) - 1) << (W - 3) for y in range(H)]
    for y in range(a, H):
        board[y] |= 1
    FULL = (1 << W) - 1
    # Reject partial fillings if an open vertical interval cannot be tiled.
    heights = {u * a + v * b for u in range(H // a + 1) for v in range(H // b + 1)}

    def can_continue(x, u):
        for p in range(x, x + u):
            n = 0
            for i in range(H):
                if board[i] >> p & 1:
                    if n not in heights:
                        return False
                    n = 0
                else:
                    n += 1
            if n not in heights:
                return False
        return True

    def visit():
        v = 0
        for line in board:
            v |= FULL ^ line
        if not v:
            return 1
        x = (v & -v).bit_length() - 1
        y = next(i for i, row in enumerate(board) if not row >> x & 1)
        ans = 0
        for u, t in ((a, b), (b, a)):
            if x + u > W or y + t > H:
                continue
            mask = ((1 << u) - 1) << x
            if any(board[i] & mask for i in range(y, y + t)):
                continue
            for i in range(y, y + t):
                board[i] |= mask
            if can_continue(x, u):
                ans += visit()
            for i in range(y, y + t):
                board[i] ^= mask
        return ans

    return visit()


def exchange():
    bits = ex.word()
    assert len(bits) == 212
    for a in [*range(5, 102, 2), 2**20 + 1, 2**511 + 1, 2**4096 + 1, 2**8192 + 1]:
        b = a + 2
        W = b * b
        H = a + b
        c = b * (a + 1) // 2
        assert gcd(a, b) == 1 and c % a == 1 and c % b == 0 and c + a * b > W - 3
        assert W * H - (2 * a + 6) * a * b == 2 * b * H - 4 * a * b == 4 * b
        z = Instance(W, H, a, b, 2 * a + 6)
        holes = (ss.Hole(0, 1, b, a), ss.Hole(W - 3, W, b, 0))
        L = ss.read(z, [], holes, bits, max_edits=0)
        assert len(L.grids) == 4 and sum(c1 * r for x, y, w, h, c1, r in L.grids) == z.n
        assert {x for x, y, w, h, c1, r in L.grids} == {0, 1, c}
        assert {x + c1 * w for x, y, w, h, c1, r in L.grids} == {c, W - 3, W}
        assert L.vacancies == ((0, a, 1, b), (W - 3, 0, 3, b))
        Z = Instance(2 * b, H, a, b, 4)
        assert not ss.verify(
            Z, [], (ss.Hole(0, 1, b, a), ss.Hole(2 * b - 3, 2 * b, b, 0)), bits, max_edits=0
        )
        if a < 30:
            assert direct(W, a, b) == 1 and direct(2 * b, a, b) == 0
            paint(z, L)
            stats["literal wide+narrow pairs"] += 1
        stats["common fixed words"] += 1
    print("49x12 and 14x12 exact-cover counts", direct(49, 5, 7), direct(14, 5, 7), flush=True)


def diagonal(k):
    a, b = 3 * k + 1, 4 * k + 1
    c, e = 3 * b, 4 * a
    W, H = k * c + 1, k * e - 1
    z = Instance(W, H, a, b, 12 * k * k)
    assert z.waste == k - 1 and max(W, H) < a * b
    assert W % a == a - k + 1 and H % a == a - 1 and W % b == 1 and H % b == k - 1
    assert min(W % a * (H % a), (b - W % b) * (b - H % b)) > k - 1
    stats["residue examples"] += 1
    if k > 12:
        return
    layers = []
    for i, j in product(range(k), repeat=2):
        x, y = j * c + int(j > i), i * e - int(i > j)
        layers.append(Grid(x, y, *((a, b, 4, 3) if i == j else (b, a, 3, 4))))
    holes = tuple((j * c, j * e - 1, 1, 1) for j in range(1, k))
    L = Layout(tuple(layers), holes)
    paint(z, L)
    for p, q, w, h in holes:
        assert p % b == 0 and q % a == a - 1
    if k == 5:
        assert z == Instance(316, 319, 16, 21, 300)
        x, H0, bits = ss.extract(z, L)
        out = ss.read(z, x, H0, bits, max_edits=0)
        assert out.vacancies == holes
        paint(z, out)
        print("316x319", len(layers), "original grids, vacant cells", holes)
        print("short word bits", len(bits), "reconstructed grids", len(out.grids), flush=True)


def deform():
    z = Instance(24, 7, 3, 4, 7)
    initial = Layout(
        (
            Grid(0, 0, 4, 3, 1, 1),
            Grid(16, 0, 4, 3, 2, 1),
            Grid(0, 3, 3, 4, 2, 1),
            Grid(18, 3, 3, 4, 2, 1),
        ),
        ((4, 0, 12, 3), (6, 3, 12, 4)),
    )
    specs = (mv.Spec(12, 3, 4, 0), mv.Spec(12, 4, None, 3))
    answer = mv.read(z, specs, mv.encode(z, specs, initial), max_edits=0)
    paint(z, initial)
    paint(z, answer)
    assert answer.vacancies == ((3, 3, 12, 4), (4, 0, 12, 3))
    assert sorted(tiles(z, answer)) == sorted(
        [(x, 0, 4, 3) for x in (0, 16, 20)] + [(x, 3, 3, 4) for x in (0, 15, 18, 21)]
    )


def reach():
    # Embed all three named comparisons and their other directed predecessor.
    phases_A = (1, 2)
    phases_B = (1, 0)
    cut = {
        (i, j): next(t for t in range(6) if t % 3 == phases_A[i] and t % 2 == phases_B[j])
        for i, j in product(range(2), repeat=2)
    }
    assert cut[0, 1] == 4 and cut[1, 1] == 2 and cut[1, 0] == 5 and cut[0, 0] == 1
    reached = {(0, 1, 0)}
    stack = list(reached)
    while stack:
        i, j, x = stack.pop()
        candidates = []
        if i == 0:
            candidates.append((1, j, x))
        if j == 1:
            candidates.append((i, 0, x))
        if x < 11 and (x + 1) % 6 != cut[i, j]:
            candidates.append((i, j, x + 1))
        if x > 0 and x % 6 != cut[i, j]:
            candidates.append((i, j, x - 1))
        for q in candidates:
            if q not in reached:
                reached.add(q)
                stack.append(q)
    for i, j, end in [(0, 1, 3), (1, 1, 7), (1, 0, 10), (0, 0, 6)]:
        assert {v for p, q, v in reached if (p, q) == (i, j)} == set(range(end + 1))
    print("full 2x2 comparison DAG reachable endpoints 3 7 10 and 6", flush=True)


if __name__ == "__main__":
    exchange()
    for k in [*range(2, 101), 2**10, 2**1024, 2**8192]:
        diagonal(k)
    deform()
    reach()
    print(dict(stats))
    print("PASS")
