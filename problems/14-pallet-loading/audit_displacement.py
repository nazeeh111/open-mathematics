"""Recheck the displacement bound on actual layouts and the arithmetic families.

Run python3 -B audit_displacement.py in the pallet problem directory. The project readers supply
tiles. The coverage check uses unit-row bitsets, and reconstructs the proof
counts from the physical positions.
"""

from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass, replace
from itertools import pairwise
from math import gcd

import inverse_stacks as inv
import reverse_steps as back
from audit_turns import check as physical_check
from cyclic import Grid, verify_grids


def candidates(a, b, s, t):
    """Bounded audit only, enumerating the first two lines of the test."""
    h, e, xi, phi = pow(b, -1, a), s * t * b % a, s * b % a, t * b % a
    d, m = (h * b - 1) // a, s * t // a
    assert e > 0 and s + h * e < a
    results = set()
    for U, V in ((xi, phi), (xi - a, phi - a)):
        B, F = (s * V - e) // a, (e * b - U * V) // a
        assert (s * V - e) % a == 0 and (e * b - U * V) % a == 0
        j, k = (b * s - U) // a, (h * V - t) // a
        assert b * m + U * k == h * b * B - a * j * k
        if F < 0:
            continue
        results.update(
            (delta, L, R)
            for delta in range(e + 1)
            for L in range(-(e - delta) - (delta // h), e - delta + 1)
            for R in range(F + 1)
            if (L + d * delta - B - h * R) % a == 0
        )
    return sorted(results)


@dataclass(frozen=True)
class FirstHeight:
    """The three grids per step and the two finishing grids of the theorem."""

    a: int
    b: int
    s: int
    t: int
    R: int

    def __post_init__(self):
        a, b, s, t = self.a, self.b, self.s, self.t
        h = pow(b, -1, a)
        e = s * t * b % a
        xi, eta = s * b % a, a - t * b % a
        assert 0 < e and s + h * e < a and xi > eta and e * b == (a - xi) * eta
        assert h * eta < a and s * eta + e == a * e and eta % e == 0
        assert self.R >= b * (eta // e) - (h * b - 1) // a * e

    @property
    def count(self):
        return (self.a + self.s) * (self.t * self.b + self.a * self.R) // self.a

    def tile_at(self, index):
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        a, b, s, t = self.a, self.b, self.s, self.t
        h, e = pow(b, -1, a), s * t * b % a
        K = (a - t * b % a) // e
        n = b // K
        Z = (a - h * e) * b
        E = Z + e
        H = (K + 1) * Z + e
        vertical = n * (K + 1) * (a - h * e)
        horizontal = s * (E // a)
        step = vertical + horizontal

        def tile(x, y, w, v, width, offset):
            row, column = divmod(offset, width)
            return Grid(x + column * w, y + row * v, w, v, 1, 1)

        if index >= K * step:
            z = index - K * step
            if z < horizontal:
                return tile(a * b, K * Z, b, a, s, z)
            return tile(0, H, b, a, a + s, z - horizontal)
        j, z = divmod(index, step)
        x = j * a * n
        bottom = n * (j + 1) * (a - h * e)
        if z < bottom:
            return tile(x + s * b, 0, a, b, n, z)
        if z < vertical:
            return tile(x, (j + 1) * Z + e, a, b, n, z - bottom)
        return tile(x, j * Z, b, a, s, z - vertical)


def physical_paths(W, H, a, b, residue, starts, vacancies, lows, highs, delta, mu):
    """Find the actual common columns and follow the free paths across joins."""
    h, D = pow(b, -1, a), len(highs)
    sample = set(range(residue, W, b))
    hits = sorted((y, x + (residue - x) % b) for x, y in starts if (residue - x) % b < a)
    holes = [(y, x) for x, y in vacancies if x in sample]
    dirty = {x for y, x in holes}
    assert len(holes) == mu and len(hits) == a * D + h * delta

    def on_row(y):
        return {col: (j, z) for j, (z, col) in enumerate(hits, 1) if z <= y < z + b}

    # The two ends can choose their columns independently.
    bot = on_row(highs[0])
    top = on_row(lows[-1] + b)
    assert min(len(bot), len(top)) >= a
    first = min(set(bot) - dirty - {x for y, x in hits if y <= lows[0]})
    last = min(set(top) - dirty - {x for y, x in hits if y > highs[-1]})
    A, B = [bot[first][1]], []
    assert A[0] % a == 0 and lows[0] < A[0] <= highs[0]
    for i in range(1, D):
        assert lows[i] >= lows[i - 1] + b and highs[i] >= highs[i - 1] + b
        below, above = on_row(lows[i - 1] + b), on_row(highs[i])
        assert min(len(below), len(above)) >= a
        forbidden = {c for y, c in hits[i * a : i * a + h * delta]}
        x = min((set(below) & set(above)) - dirty - forbidden)
        j, y = below[x]
        k, z = above[x]
        assert j <= i * a and k > i * a + h * delta
        assert lows[i - 1] < y <= highs[i - 1] and lows[i] < z <= highs[i]
        assert z >= y + b and (z - y - b) % a == 0
        assert not any(c == x and y < u < z for u, c in hits)
        B.append(y)
        A.append(z)
    B.append(top[last][1])
    assert lows[-1] < B[-1] <= highs[-1] and (H - B[-1] - b) % a == 0
    L = sum(A) - sum(B)
    if 2 * h * mu >= a:
        return L

    # Only starts and vacancies have nonzero weight. Cuts include their row.
    events = {x: [] for x in sample}
    for y, x in hits:
        events[x].append((y, 1))
    for y, x in holes:
        events[x].append((y, h))

    def ordinary(x, lo, hi):
        return sum(w for y, w in events[x] if lo < y <= hi)

    def reserved(i):
        selected = hits[i * a + h * delta : (i + 1) * a]
        assert all(lows[i] < y <= highs[i] for y, x in selected)
        columns = {x: y for y, x in selected}
        assert len(columns) == a - h * delta
        return columns

    old = reserved(0)
    paths = {x: ordinary(x, -1, highs[0]) for x in sample - old.keys()}
    loops = [ordinary(x, -1, z - 1) + h * (A[0] - z) for x, z in old.items()]
    for i in range(1, D):
        new = reserved(i)
        lo, hi = highs[i - 1], highs[i]
        out = {x: paths[x] + ordinary(x, lo, hi) for x in sample - old.keys() - new.keys()}
        for x, y in zip(sorted(new.keys() - old.keys()), sorted(old.keys() - new.keys())):
            start = paths[x] + ordinary(x, lo, new[x] - 1)
            assert start % a == h * new[x] % a
            end = start + h * (A[i] - new[x]) + h * (old[y] - B[i - 1])
            assert end % a == (h * old[y] + 1) % a
            out[y] = end + ordinary(y, lo, hi)
        for x in old.keys() & new.keys():
            loops.append(
                ordinary(x, old[x], new[x] - 1) + h * (A[i] - new[x] + old[x] - B[i - 1])
            )
        assert out.keys() == sample - new.keys()
        paths, old = out, new

    loops.extend(h * (z - B[-1]) + ordinary(x, z, H) for x, z in old.items())
    assert all(v >= 0 and v % a == 0 for v in loops)
    ends = [v + ordinary(x, highs[-1], H) for x, v in paths.items()]
    s, t = W // b - a, h * H % a
    assert len(ends) == s + h * delta and all(v % a == t for v in ends)
    assert sum(ends) + sum(loops) == h * (delta + mu) + h * delta * D + (a - h * delta) * h * L
    if min(ends) >= t:
        assert s * t // a <= h * (delta * ((D - h * L - t) // a) + L)
    if W == 992 and H == 1634:
        assert len(ends) == 10 and max(ends) < 0
    return L


def replay(W, H, a, b, plan):
    assert plan.count == W * H // (a * b)
    h, e = pow(b, -1, a), W * H // b % a
    Q, t = W // b, h * H % a
    s, R = Q - a, (H - t * b) // a
    assert 0 < e and 0 < s < a and s + h * e < a and R >= 0
    rows = [(1 << W) - 1] * H
    starts = []
    for idx in range(plan.count):
        tile = plan.tile_at(idx)
        x, y, w, v = tile.x, tile.y, tile.w, tile.h
        assert 0 <= x <= W - w and 0 <= y <= H - v and {w, v} == {a, b}
        mask = ((1 << w) - 1) << x
        for m in range(y, y + v):
            assert rows[m] & mask == mask
            rows[m] ^= mask
        if w == a:
            starts.append((x, y))
    if (W, H, a, b) == (80, 145, 7, 8):
        # The illustrated thread uses seven starts on the right and twelve
        # on the left. The group at rows 48 and 49 counts only once.
        assert sorted(y for x, y in starts if x <= 56 < x + a) == list(range(0, 96, 8))
        assert sorted(y for x, y in starts if x <= 16 < x + a) == list(range(49, 145, 8))
        assert sorted(y for x, y in starts if x <= 32 < x + a) == list(range(0, 48, 8)) + list(
            range(97, 145, 8)
        )
    vacancies = []
    for y, mask in enumerate(rows):
        while mask:
            least = mask & -mask
            vacancies.append((least.bit_length() - 1, y))
            mask -= least
    assert len(vacancies) == e * b
    cx, cy = Counter(x % b for x, y in vacancies), Counter(y % b for x, y in vacancies)
    mu, delta = min(cx[i] for i in range(b)), min(cy[i] for i in range(b))
    assert mu + delta == e
    J = next(i for i in range(b) if cx[i] == mu)
    d = (h * b - 1) // a
    P = sorted(y for x, y in starts)
    S = sorted(y for x, y in starts if (J - x) % b < a)
    T = [sorted(y for x, y in vacancies if y % b == j) for j in range(b)]
    Tstar = [sorted(y for x, y in vacancies if y % b == j and x % b == J) for j in range(b)]
    D = len(P) // b
    assert D >= t + s * t // a and len(P) == D * b + d * delta
    expected = set()
    for alpha in [i for i in range(b) if cy[i] == delta][:2]:
        marked = {y for y in range(-2 * b, H + 2 * b + 1) if cy[y % b] == delta}
        empty = [
            c
            for c in range(alpha - 2 * b, H + 2 * b, b)
            if bisect_right(P, c) == bisect_right(P, c + b)
        ]
        for c, cc in pairwise(empty):
            for j in range(b):
                if bisect_right(Tstar[j], c + b) == bisect_right(Tstar[j], cc + b):
                    marked.update(range(c + b + 1 + (j - c - 1) % b, cc, b))
        cuts = sorted(marked)
        l, v = [], []
        old = None
        for y in cuts:
            j = y % b
            theta = bisect_right(T[j], y) - b * bisect_right(Tstar[j], y)
            G, res = divmod(bisect_right(P, y), b)
            assert 0 <= theta <= delta and res == d * theta
            assert bisect_right(S, y) == a * G + h * theta
            if old is not None and G != old[0]:
                assert G == old[0] + 1
                l.append(old[1])
                v.append(y)
            old = G, y
        assert len(l) == len(v) == D
        L = physical_paths(W, H, a, b, J, starts, vacancies, l, v, delta, mu)
        assert -(mu + delta // h) <= L <= mu and (D - h * L - t) % a == 0
        c = (D - h * L - t) // a
        assert D <= (H + b - 1) // b and c * b + d * L <= R
        if delta == 0 and abs(L) == e:
            for j in range(b):
                values = {0}
                running = 0
                for y, amount in sorted(Counter(T[j]).items()):
                    running += amount
                    values.add(running)
                assert all(k * b in values for k in range(running // b + 1))
                assert all(
                    any(k * b < z < (k + 1) * b for z in values) for k in range(running // b)
                )
        assert any(dd == delta and z == L for dd, z, rc in candidates(a, b, s, t))
        expected.add(L)
    assert 2 * e >= a or len(expected) == 1
    return delta, mu, L


def family():
    stats = Counter()
    for h in range(2, 7):
        for K in range(2, 10):
            for r in range(1, K):
                for e in range(1, 6):
                    for x in range(K * e + 1, K * e + 14):
                        a, left = divmod(K * h * x + 1, r)
                        if left or a <= h * (x + e):
                            continue
                        b, s, t = K * (a - x), h * x, a - h * K * e
                        assert gcd(a, b) == 1 and pow(b, -1, a) == h
                        assert candidates(a, b, s, t) == ([(0, -e, 0)] if r == 1 else [])
                        for p in (1, K, 13 * K):
                            W, H = (a + s) * b, (p * a + t) * b
                            N = W * H // (a * b)
                            if r == 1 and p >= K:
                                plan = back.find(W, H, a, b)
                                assert plan and back.verify(W, H, a, b, N, plan)
                                stats["r=1 positive"] += 1
                            elif r > 1:
                                _, plan = inv.bounds(W, H, a, b)
                                assert (
                                    plan
                                    and plan.count == N - 1
                                    and inv.verify(W, H, a, b, N - 1, plan)
                                )
                                assert not inv.verify(W, H, a, b, N, plan)
                                assert back.find(W, H, a, b) is None
                                stats["r>1 ruled out"] += 1
    print(dict(stats))


class Joined:
    """Stack opposite orientation choices to force both kinds of deficit."""

    def __init__(self, x, y, first_count, second_count):
        a = 2 * x * y - 1
        b = a + (a + 1) // 2
        self.a, self.b = a, b
        self.width, self.part_height = (a + 2 * x) * b, (a + 2 * y) * b
        self.first = inv.Inverse(a, b, 2, x, 2 * y, 1, 1, False, True)
        self.second = inv.Inverse(a, b, 2, y, 2 * x, 1, 1, False, False)
        self.first_count = first_count
        self.height = self.part_height * (first_count + second_count)
        self.count = self.first.count * first_count + self.second.count * second_count

    def tile_at(self, i):
        part, index = divmod(i, self.first.count)
        plan = self.first if part < self.first_count else self.second
        tile = plan.tile_at(index)
        return replace(tile, y=tile.y + self.part_height * part)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to retain the checks.")
    family()
    assert candidates(19, 29, 12, 13) == [(0, -2, 0), (0, 0, 1)]
    assert candidates(13, 24, 5, 9) == []
    assert candidates(13, 23, 5, 6) == []
    for a, b, s, t, R in [
        (7, 8, 3, 5, 15),
        (21, 32, 10, 13, 58),
        (16, 27, 5, 7, 76),
        (9, 10, 4, 7, 19),
        (25, 63, 8, 19, 184),
    ]:
        W, H = (a + s) * b, t * b + R * a
        print("testing first height", a, b, s, t, R)
        first = FirstHeight(a, b, s, t, R)
        for dr in (0, 1):
            plan = replace(first, R=R + dr)
            arg = W, H + dr * a, a, b
            print("new height", arg, plan.count, "delta mu L", replay(*arg, plan))
            physical_check(*arg, plan.count, (plan.tile_at(i) for i in range(plan.count)))
            scaled = 7 * W + 6, 7 * (H + dr * a) + 2, 7 * b, 7 * a
            physical_check(*scaled, plan.count, (plan.tile_at(i) for i in range(plan.count)))
        try:
            replace(first, R=R - 1)
        except AssertionError:
            pass
        else:
            raise AssertionError("threshold test bypassed")
    a, b, s, t = 21, 32, 10, 13
    W, H = (a + s) * b, t * b + 57 * a
    base = (a + t) * b
    _, low = inv.bounds(W, base, a, b)
    n = W * H // (a * b) - 1
    assert low.count + (H - base) // a * (a + s) == n == 2380
    physical_check(
        W,
        H,
        a,
        b,
        n,
        [low.tile_at(i) for i in range(low.count)]
        + [Grid(0, base, b, a, a + s, (H - base) // a)],
    )
    for z in (2**7, 2**85):
        h = e = K = z
        x = K * e + 1
        a = K * h * x + 1
        b = K * (a - x)
        s, t = h * x, a - h * K * e
        R = K * b - (h * K - 1) * e
        first = FirstHeight(a, b, s, t, R)
        args = (a + s) * b, t * b + R * a, a, b
        for idx in [0, first.count // 2, first.count - 1]:
            assert verify_grids(*args, 1, [first.tile_at(idx)])
        print("indexed threshold count bits", first.count.bit_length())
    for h, K, r, e, x in [(2, 4, 3, 1, 7), (3, 3, 2, 1, 5), (2, 4, 3, 2, 10)]:
        a = (K * h * x + 1) // r
        b, s, t = K * (a - x), h * x, a - h * K * e
        W, H = (a + s) * b, (K * a + t) * b
        N = W * H // (a * b)
        args = 7 * H + 5, 7 * W + 3, 7 * b, 7 * a
        _, plan = inv.bounds(*args)
        assert inv.verify(*args, N - 1, plan) and not inv.verify(*args, N, plan)
        physical_check(*args, N - 1, (plan.tile_at(i) for i in range(N - 1)))
        print("lower layout", (W, H, a, b, N - 1), "scaled rotated five-input sweep passed")
    examples = [(992, 1760, 21, 32), (874, 1610, 13, 46)]
    for W, H, a, b in examples:
        plan = back.find(W, H, a, b) or inv.bounds(W, H, a, b)[1]
        print("area layout", (W, H, a, b, plan.count), "delta mu L", replay(W, H, a, b, plan))
    for x, y, delta, mu in ((2, 3, 1, 1), (2, 5, 1, 2), (2, 5, 2, 1), (3, 4, 2, 2)):
        mixed = Joined(x, y, delta, mu)
        args = mixed.width, mixed.height, mixed.a, mixed.b
        actual = replay(*args, mixed)
        assert actual == (delta, mu, mu)
        print("mixed layout", (*args, mixed.count), "delta mu L", actual)
    summaries = Counter()
    extra_tiles = 0
    for a in range(5, 16):
        for b in range(a + 1, 2 * a):
            if gcd(a, b) != 1:
                continue
            h = pow(b, -1, a)
            for x in range(1, (a - 1) // h + 1):
                s = h * x
                for t in range(1, a):
                    e = x * t % a
                    if not (e > 0 and s + h * e < a):
                        continue
                    W, H = (a + s) * b, (2 * a + t) * b
                    plan = back.find(W, H, a, b) or inv.bounds(W, H, a, b)[1]
                    if plan and plan.count == W * H // (a * b):
                        summaries[replay(W, H, a, b, plan)] += 1
                        extra_tiles += plan.count
    print(
        sum(summaries.values()),
        "additional layouts,",
        extra_tiles,
        "tiles by (delta,mu,L)",
        dict(summaries),
    )


if __name__ == "__main__":
    main()
