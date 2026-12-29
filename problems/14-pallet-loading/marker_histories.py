"""Replay the finite phase calculation for 899 by 1479 and 19 by 29.

Run python3 -B marker_histories.py. Only the standard library is used. The lower
witness is checked cell by cell. Two independent counts use forward signed
transfers and a meeting of outer-width profiles, respectively. The geometric
exclusion of those histories is proved in the paper.
"""

from collections import Counter
from functools import lru_cache
from typing import NamedTuple

# Input and output positions of each layer on the transposed board.
LAYERS = (
    ((377, 116, 58), (287, 115, 57)),
    ((548, 173, 115), (439, 172, 114)),
    ((700, 433, 172), (699, 343, 171)),
    ((757, 604, 229), (756, 495, 228)),
    ((814, 756, 489), (813, 755, 399)),
    ((871, 813, 660), (870, 812, 551)),
)


def witness():
    """Place the lower witness on width 1479, height 899, with no imports."""
    width, height = 1479, 899
    empty = [(1 << width) - 1] * height
    tiles = Counter()
    grids = 0

    def fill(left, right, y, w, h, rows):
        nonlocal grids
        assert 0 <= left <= right <= width and (right - left) % w == 0
        assert 0 <= y <= height - rows * h and {w, h} == {19, 29}
        grids += int(left < right)
        for x in range(left, right, w):
            bits = ((1 << w) - 1) << x
            for bottom in range(y, y + rows * h, h):
                tiles[w] += 1
                for v in range(bottom, bottom + h):
                    assert empty[v] & bits == bits
                    empty[v] ^= bits

    old = (0, 0, 0)
    for i, (start, stop) in enumerate(LAYERS):
        for j in range(3):
            fill(old[j], start[j], 58 * i + 57 * j, 29, 19, 3)
        for j, (left, right) in enumerate(zip(start + (0,), (width,) + stop)):
            fill(left, right, 58 * i + 57 * j, 19, 29, 2)
        old = stop
    for j, left in enumerate(old):
        fill(left, width, 348 + 57 * j, 29, 19, 3)
    fill(0, width, 519, 29, 19, 20)
    loss = sum(mask.bit_count() for mask in empty)
    assert loss == 609 and tiles == {19: 870, 29: 1542}
    print(
        "lower witness, grids",
        grids,
        "width 19",
        tiles[19],
        "width 29",
        tiles[29],
        "tiles",
        sum(tiles.values()),
        "vacant cells",
        loss,
    )


def ranks(*pairs):
    """Phase profile. Coincident phases have their counts added."""
    h = [0] * 19
    for phase, count in pairs:
        h[phase] += count
    assert sum(h) == 12 and min(h) >= 0
    return tuple(h)


class Layer(NamedTuple):
    # Numbers of vertical slots with offset strictly above threshold 0 or 1.
    a: int
    b: int
    # Cumulative vacancies at the two thresholds.
    t: int
    u: int
    h: tuple

    @property
    def early(self):
        return 29 - self.a

    @property
    def middle(self):
        return self.a - self.b

    @property
    def late(self):
        return self.b


@lru_cache(None)
def changes(old, spent):
    """All one-threshold solutions of g = 19(new-old) + 29d."""
    out = []
    for d in range(-12, 13):
        for g in range(29 * d % 19, 30 - spent, 19):
            new = old + (g - 29 * d) // 19
            if 0 <= new <= 29:
                out.append((new, spent + g, d))
    return out


def phase_pair(h, options, *others):
    """Read a pair of ranks after removing the listed other ranks."""
    answers = [f for f in options if h == ranks((f, 2), *others)]
    assert len(answers) == 1
    return answers[0]


def check_early(v):
    """v[k] is the layer just after marker k."""
    p = v[15].h[17]
    assert p in (5, 7, 9, 10)
    assert v[15].t + v[15].u > 0 and v[46].t + v[46].u < 58
    assert v[15] == v[16] and v[16].middle == 0
    assert v[15].h == ranks((0, 12 - p), (17, p))
    assert v[17].early == 13
    b = ((17, p), (18, 10 - p))
    f = {k: phase_pair(v[k].h, range(8), *b) for k in range(17, 30)}
    assert f[17] in (0, 1) and f[29] in (6, 7)
    q = v[30].h[16]
    assert 1 <= q <= p
    moved = ((16, q), (17, p - q), (18, 10 - p))
    assert v[30].h == ranks((f[29], 2), *moved)
    f[31] = phase_pair(v[31].h, (7, 8), *moved)
    assert v[32].h == ranks((f[31], 2), (16, 10))
    for k in range(33, 47):
        assert v[k].h[16] == 10
    assert v[46].a in (3, 6)
    if v[46].a == 6:
        assert v[47].t + v[47].u < 58
        assert v[46].late == v[47].late == 0 and v[47].a == 3
        assert v[47].h[16] == 10


def check_middle(v):
    p = v[19].h[17]
    t = 10 - p
    assert p in (0, 1, 3, 5, 7, 9, 10)
    i = phase_pair(v[16].h, range(9), (0, 10))
    r = phase_pair(v[34].h, range(8, 17), (16, 10))
    assert v[16].early == 3 * i and v[16].late == 0
    assert v[34].late == 3 * (16 - r) and v[34].early == 0
    if i:
        assert v[1].t + v[1].u == 0 and v[2].t + v[2].u > 0
        assert v[2].early == 3 and v[2].h == ranks((0, 10), (1, 2))
        assert all(v[k].h[0] == 10 for k in range(2, 17))
    if r < 16:
        assert v[48].late == 3 and v[48].h == ranks((16, 10), (15, 2))
        assert all(v[k].h[16] == 10 for k in range(34, 49))
    base = ((17, p), (18, t))
    f = {k: phase_pair(v[k].h, range(17), *base) for k in range(19, 32)}
    # t < 3 is the reflection of t >= 9.
    if t >= 3:
        assert v[19].t + v[19].u > 0 and v[48].t + v[48].u < 58
        assert r <= 14 and f[31] <= 14
        n = v[32].h[16]
        assert 0 <= n <= p
        upper = ((17, p - n), (18, t), (16, n))
        assert v[32].h == ranks((f[31], 2), *upper)
        assert v[33].h == ranks((r, 2), *upper)
    if min(p, t) >= 3:
        assert i >= 2 and f[19] >= 2
        m = v[17].h[0]
        assert 0 <= m <= t
        lower = ((17, p), (18, t - m), (0, m))
        assert v[17].h == ranks((i, 2), *lower)
        assert v[18].h == ranks((f[19], 2), *lower)
    if t >= 9:
        assert r <= 11 and f[31] <= 11
        if v[19].early >= 14:
            assert i == 8 and v[19].early == 16 - 2 * p
            z = ((0, 7), (17, p), (18, 3 - p))
            assert v[17].h == ranks((8, 2), *z)
            assert v[18].h == ranks((10, 2), *z)
            assert v[17].late == 5 and v[18].late == 2 and f[19] == 10
            assert v[17].u - v[16].u == 8 and v[18].u - v[17].u == 1
            return True
    return False


def reverse(v, D):
    """After reflection, the layer just after k comes from before D-k."""
    h = lambda a: tuple(a[(16 - j) % 19] for j in range(19))
    return [Layer(29 - c.b, 29 - c.a, 29 - c.u, 29 - c.t, h(c.h)) for c in reversed(v[:-1])] + [
        v[-1]._replace(a=29 - v[-1].b, b=29 - v[-1].a)
    ]


@lru_cache(None)
def outer_choices(width, budget, direction):
    """Supply a width in two ways, before and after a possible vacancy.

    The horizontal slot count is unique since it lies between 0 and 12
    and 2 is the inverse of 29 modulo 19. Here direction is -1 for the
    early color and +1 for the late color.
    """
    out = []
    for holes in range(budget + 1):
        new = width + direction * holes
        horizontal = 2 * new % 19
        vertical = (new - 29 * horizontal) // 19
        if horizontal <= 12 and 0 <= vertical <= 29:
            out.append((vertical, horizontal, holes))
    return out


def prefix_widths(steps, entry, shift):
    """Compute paths to each frontier state without the signed transfers."""
    first = Layer(29 * int(entry >= 1), 29 * int(entry >= 2), 0, 0, ranks((0, 12)))
    layer = Counter({first: 1})
    for k in range(steps):
        p, q, r = ((10 * k - entry + j) % 19 for j in range(3))
        next_layer = Counter()
        for c, count in layer.items():
            slots = c.h[p] + c.h[q] + c.h[r]
            g = min(29 - c.t, 1 if not shift and p < 16 else 29)
            h = min(29 - c.u, 1 if not shift and q < 16 else 29)
            early = outer_choices(19 * c.early + 29 * c.h[p], g, -1)
            late = outer_choices(19 * c.late + 29 * c.h[r], h, 1)
            for E, left, v in early:
                for Z, right, w in late:
                    if E + Z > 29 or left + right > slots:
                        continue
                    row = list(c.h)
                    row[p], row[q], row[r] = left, slots - left - right, right
                    new = Layer(29 - E, Z, c.t + v, c.u + w, tuple(row))
                    next_layer[new] += count
        layer = next_layer
    return layer


def width_count(D, entry, shift):
    """Join two populations of partial histories using vertical reflection."""
    split = (D + 1) // 2
    left = prefix_widths(split, entry, shift)
    right = prefix_widths(D + 1 - split, 2 - entry - shift, shift)
    matches = count = 0
    for c, ways in right.items():
        profile = tuple(c.h[(16 - j) % 19] for j in range(19))
        mirror = Layer(29 - c.b, 29 - c.a, 29 - c.u, 29 - c.t, profile)
        if mirror in left:
            matches += 1
            count += ways * left[mirror]
    print(
        "direct widths, left/right/matched states and histories:",
        len(left),
        len(right),
        matches,
        count,
        flush=True,
    )
    return count


def solve(D, entry, shift):
    start = Layer(29 * int(entry >= 1), 29 * int(entry >= 2), 0, 0, ranks((0, 12)))
    end = entry + shift
    target = Layer(29 * int(end >= 1), 29 * int(end >= 2), 29, 29, ranks((16, 12)))
    # A safe backward test: allow arbitrary changes among the three active
    # phases, even if no threshold equation would permit such a change.
    suffix = [{16} for _ in range(D + 2)]
    for k in range(D, -1, -1):
        active = {(29 * k - entry + j) % 19 for j in range(3)}
        suffix[k] = suffix[k + 1] | (active if suffix[k + 1] & active else set())
    edges = {}

    @lru_cache(None)
    def visit(k, c):
        if k > D:
            return int(c == target)
        p, q, r = ((29 * k - entry + j) % 19 for j in range(3))
        count = 0
        for a, t, x in changes(c.a, c.t):
            for b, u, y in changes(c.b, c.u):
                if a < b:
                    continue
                # A column supplement gives only one hole in each phase < 16.
                if shift == 0 and ((p < 16 and t - c.t > 1) or (q < 16 and u - c.u > 1)):
                    continue
                h = list(c.h)
                h[p] -= x
                h[q] += x - y
                h[r] += y
                if any(h[j] < 0 or (h[j] and j not in suffix[k + 1]) for j in (p, q, r)):
                    continue
                z = Layer(a, b, t, u, tuple(h))
                ways = visit(k + 1, z)
                if ways:
                    count += ways
                    edges.setdefault((k, c), []).append(z)
        return count

    count = visit(0, start)
    states = visit.cache_info().currsize
    visit.cache_clear()
    stats = Counter()
    middle_profile = Counter()
    v = []

    def replay(k, c):
        if k <= D:
            for z in edges.get((k, c), []):
                v.append(z)
                replay(k + 1, z)
                v.pop()
            return
        assert c == target and len(v) == D + 1
        stats["paths"] += 1
        assert any(0 < z.b <= z.a < 29 for z in v)
        # There are only two intervals of activity and they overlap.
        active = [j for j, z in enumerate(v) if 0 < z.t < 29 or 0 < z.u < 29]
        assert active == list(range(active[0], active[-1] + 1))
        assert D == 51 and shift == 0
        # Actual spending by phase. The suffix pruning never uses these totals.
        loss = [0] * 19
        for index, (old, new) in enumerate(zip([start] + v, v)):
            p = (10 * index - entry) % 19
            loss[p] += new.t - old.t
            loss[(p + 1) % 19] += new.u - old.u
        assert loss == [1] * 16 + [14] * 3
        if entry == 0:
            if v[46].t < 29 and v[46].u < 29 and v[47].t == v[47].u == 29:
                stats["finish47"] += 1
            check_early(v)
        elif entry == 1:
            middle_profile[v[19].h[17]] += 1
            stats["exceptional"] += int(check_middle(v))
            check_middle(reverse(v, D))
        else:
            check_early(reverse(v, D))

    replay(0, start)
    assert stats["paths"] == count
    assert width_count(D, entry, shift) == count
    if D == 51 and entry == 0:
        assert stats["finish47"] == 2982
        print("both thresholds finish at marker 47:", stats["finish47"])
    if D == 51 and entry == 1:
        assert middle_profile == {0: 47, 1: 40, 3: 31, 5: 26, 7: 31, 9: 40, 10: 47}
        assert stats["exceptional"] == 2
        print("middle histories by phase-17 count:", dict(sorted(middle_profile.items())))
    print(
        f"D={D:2} entry={entry} shift={shift} states={states:6} "
        f"histories={count:5} exceptional={stats['exceptional']}",
        flush=True,
    )
    return count


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to retain the checks.")
    assert divmod(899 * 1479, 19 * 29) == (2413, 58)
    witness()
    assert [solve(D, 0, 2) for D in (28, 47)] == [0, 0]
    assert [solve(32, i, 0) for i in range(3)] == [0, 0, 0]
    assert [solve(51, i, 0) for i in range(3)] == [11840, 262, 11840]


if __name__ == "__main__":
    main()
