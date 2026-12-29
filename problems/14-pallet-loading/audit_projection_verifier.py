"""Finite checks for projection_verifier.py. Run with python3 -B.

Only the verifier is a binary-input algorithm. The small reference methods
below deliberately materialize slots, occupied cells or actual rectangles.
"""

from bisect import bisect_left
from collections import Counter
from heapq import heappop, heappush
from itertools import groupby, pairwise, product
from math import gcd
from random import Random

from cyclic import verify_grids
from signed_bands import Strip, nine

import projection_verifier as pv


def packings(W, H, a, B, C):
    """All physical packings, including empty, by cell masks."""
    choices = []
    for direction, (width, height) in enumerate(((B, a), (a, C))):
        for x, y in product(range(W - width + 1), range(H - height + 1)):
            cells = sum(
                1 << (u + W * v) for u in range(x, x + width) for v in range(y, y + height)
            )
            choices.append((cells, (direction, x, y)))

    def visit(first, used, chosen):
        yield chosen
        for i in range(first, len(choices)):
            mask, tile = choices[i]
            if not used & mask:
                yield from visit(i + 1, used | mask, chosen + (tile,))

    return tuple(visit(0, 0, ()))


def project(tiles, samples, periods):
    result = [[], []]
    for direction, x, y in tiles:
        long, short = (x, y) if direction == 0 else (y, x)
        (index,) = [
            i for i, z in enumerate(samples[direction]) if long <= z < long + periods[direction]
        ]
        result[direction].append((index, short))
    return tuple(tuple(sorted(row)) for row in result)


def compress(slots, a):
    """Group touching members, then consecutive parallel copies."""
    runs = {}
    for i, row in groupby(slots, key=lambda slot: slot[0]):
        pieces = []
        for _, x in row:
            if pieces and pieces[-1][0] + pieces[-1][1] * a == x:
                pieces[-1][1] += 1
            else:
                pieces.append([x, 1])
        for x, d in pieces:
            runs.setdefault((x, d), []).append(i)
    blocks = []
    for (x, d), indices in runs.items():
        for _, pairs in groupby(enumerate(indices), key=lambda pair: pair[1] - pair[0]):
            group = [i for _, i in pairs]
            blocks.append((group[0], len(group), x, d))
    return tuple(blocks)


def candidates(samples, length, a):
    def starts(lower):
        yield ()
        for x in range(lower, length - a + 1):
            for tail in starts(x + a):
                yield (x,) + tail

    for lines in product(tuple(starts(0)), repeat=len(samples)):
        slots = tuple((i, x) for i, xs in enumerate(lines) for x in xs)
        yield slots, compress(slots, a)


def exhaustive():
    counts = Counter()
    for W, H, a, B, C in (
        (2, 2, 1, 1, 1),
        (3, 3, 1, 2, 2),
        (2, 5, 2, 3, 3),
        (4, 4, 2, 3, 3),
        (5, 4, 2, 3, 4),
        (5, 5, 2, 4, 3),
        (5, 5, 2, 3, 3),
        (5, 6, 2, 3, 3),
        (6, 6, 2, 3, 3),
    ):
        layouts = packings(W, H, a, B, C)
        counts["physical packings"] += len(layouts)
        for p, t in product(range(B), range(C)):
            P, R = range(p, W, B), range(t, H, C)
            possible = {project(z, (P, R), (B, C)) for z in layouts}
            for (h, hb), (v, vb) in product(candidates(P, H, a), candidates(R, W, a)):
                instance = W, H, a, B, C, p, t, hb, vb
                truth = (h, v) in possible
                assert pv.complete_projections(*instance) == truth, instance
                counts["feasible" if truth else "infeasible"] += 1
                if B == C and gcd(a, B) == 1:
                    n = len(h) + len(v)
                    raw = 7 * W + 2, 7 * H + 6, 7 * B, 7 * a, max(1, n), p, t, hb, vb
                    assert pv.verify_projections(*raw) == (truth and n > 0), raw
                    counts["original inputs"] += 1
    return counts


def expand(blocks, a):
    for i, c, x, d in blocks:
        for j in range(i, i + c):
            for k in range(d):
                yield j, x + k * a


def physical(W, H, a, B, C, p, t, horizontal, vertical):
    """Exact search moving actual rectangles back from their latest starts.

    In a colliding pair, some tile must end before the other starts along
    its movable coordinate. Its neighbor's current start is an upper bound
    on that later start. Branch on these two necessary alternatives. If
    only one is possible, propagate the move without branching.
    """
    tiles = []
    for dim, (width, height, anchor, length, blocks) in enumerate(
        ((B, a, p, W, horizontal), (a, C, t, H, vertical))
    ):
        step = (width, height)[dim]
        for i, fixed in expand(blocks, a):
            point = anchor + i * step
            low, high = max(0, point - step + 1), min(point, length - step)
            if low > high or fixed < 0 or fixed + a > (H, W)[dim]:
                return False
            tiles.append((dim, fixed, width, height, low, high))

    def collisions(boxes):
        # Keep disjoint active intervals, so only two neighbors need
        # testing. A collision is enough to postpone inserting a box.
        active, ends = [], []
        for i in sorted(range(len(boxes)), key=lambda k: boxes[k][0]):
            x, y, w, h = boxes[i]
            while ends and ends[0][0] <= x:
                _, pair = heappop(ends)
                active.pop(bisect_left(active, pair))
            pair = y, i
            k = bisect_left(active, pair)
            for z, j in active[max(0, k - 1) : k + 1]:
                if max(y, z) < min(y + h, z + boxes[j][3]):
                    yield i, j
                    break
            else:
                active.insert(k, pair)
                heappush(ends, (x + w, pair))

    states = [tuple(tile[-1] for tile in tiles)]
    seen = set()
    while states:
        latest = states.pop()
        if latest in seen:
            continue
        seen.add(latest)
        boxes = [
            (fixed, z, w, h) if dim else (z, fixed, w, h)
            for z, (dim, fixed, w, h, _, _) in zip(latest, tiles)
        ]
        forced = {}
        branch = []
        for i, j in collisions(boxes):
            moves = []
            for u, v in ((i, j), (j, i)):
                dim = tiles[u][0]
                bound = boxes[v][dim] - boxes[u][dim + 2]
                if bound >= tiles[u][4]:
                    moves.append((u, bound))
            if not moves:
                break
            if len(moves) == 1:
                u, bound = moves[0]
                forced[u] = min(forced.get(u, latest[u]), bound)
            elif not branch:
                branch = moves
        else:
            if forced:
                updated = list(latest)
                for u, bound in forced.items():
                    updated[u] = bound
                states.append(tuple(updated))
            elif branch:
                for u, bound in branch:
                    states.append(latest[:u] + (bound,) + latest[u + 1 :])
            else:
                return True
    return False


def random_blocks(rng, W, H, a, B, p):
    n = len(range(p, W, B))
    blocks = []
    for _ in range(rng.randrange(1, 5)):
        i, x = rng.randrange(n), rng.randrange(H - a + 1)
        c = rng.randrange(1, n - i + 1)
        d = rng.randrange(1, min((H - x) // a, 5) + 1)
        if all(
            max(i, j) >= min(i + c, j + k) or max(x, y) >= min(x + d * a, y + e * a)
            for j, k, y, e in blocks
        ):
            blocks.append((i, c, x, d))
    return tuple(blocks)


def repeated():
    counts = Counter()
    rng = Random(72762)
    for long_periods, trials in ((False, 500), (True, 75)):
        for _ in range(trials):
            a = rng.randrange(1, 4)
            if long_periods:
                B, C = rng.randrange(70, 103), rng.randrange(60, 97)
                W, H = rng.randint(B, 2 * B), rng.randint(C, 2 * C)
            else:
                B, C = rng.randrange(a + 1, a + 5), rng.randrange(a + 1, a + 5)
                W, H = rng.randint(2 * B, 7 * B), rng.randint(2 * C, 7 * C)
            p, t = rng.randrange(B), rng.randrange(C)
            h = random_blocks(rng, W, H, a, B, p)
            v = random_blocks(rng, H, W, a, C, t)
            case = W, H, a, B, C, p, t, h, v
            truth = physical(*case)
            assert pv.complete_projections(*case) == truth, case
            counts["feasible" if truth else "infeasible"] += 1
            x, y = pv._reduce(pv._Axis(W, B, p, h), pv._Axis(H, C, t, v), a)
            counts["period reduced"] += x.period < B or y.period < C
            counts["omissions"] += len(x.retained) < x.count or len(y.retained) < y.count
    return counts


def both_reductions():
    """The four-block family from the independent projection review."""
    counts = Counter()
    for a, I, J, loss, o in product(range(1, 6), (6, 9), (7, 10), (0, 1), range(5)):
        B, C = 75 * a + 9 + o, 96 * a + 13 - o
        p = (2 * a, 2 * a + 1, B - a - 1, B - a, B // 2)[o]
        t = (3 * a + 1, 3 * a, C - a, C - a - 1, C // 2 + 1)[o]
        W, H = p + I * B, t + J * C - loss
        h = ((0, I, t - a, 1), (0, 1, t + C, ((J - 1) * C - loss) // a))
        v = ((0, 1, 0, W // a), (1, J - 1, p - a, 1))
        original = W, H, a, B, C, p, t, h, v
        truth = loss == 0 or p % a == 0
        counts["feasible" if truth else "infeasible"] += 1
        x, y = pv._Axis(W, B, p, h), pv._Axis(H, C, t, v)
        x, y = pv._mark(x, y, a), pv._mark(y, x, a)
        assert len(x.retained) < x.count and len(y.retained) < y.count
        for phase in range(3):
            case = (
                x.length,
                y.length,
                a,
                x.period,
                y.period,
                x.residue,
                y.residue,
                x.blocks,
                y.blocks,
            )
            assert physical(*case) == truth, (phase, original)
            assert pv.complete_projections(*case) == truth, (phase, original)
            counts["physical comparisons"] += 1
            if phase == 0:
                x, y = pv._shorten(x, y, a)
                assert x.period < B
            if phase == 1:
                y, x = pv._shorten(y, x, a)
                assert y.period < C
    return counts


def full_bounds(x, y, a):
    """All horizontal retained slots, with direct cell tests at sampled rows."""
    occupied = [0] * y.length
    for j, u in expand(y.blocks, a):
        occupied[y.at(j)] |= ((1 << a) - 1) << u
    layers = []
    for i in x.retained:
        p = x.at(i)
        choices = [
            (q + x.period - p, ((1 << x.period) - 1) << q)
            for q in range(x.length - x.period + 1)
            if q <= p < q + x.period
        ]
        data = {}
        for k, z in expand(x.blocks, a):
            if k != i:
                continue
            forbidden = 0
            for row in range(z, z + a):
                forbidden |= occupied[row]
            values = [u for u, mask in choices if not (mask & forbidden)]
            if not values:
                return None
            data[z] = [min(values), max(values)]
        layers.append((p, data))
    for direction in (0, 1):
        rows = layers[::-1] if direction else layers
        for (_, earlier), (_, later) in pairwise(rows):
            for z, bounds in later.items():
                for q in range(z - a + 1, z + a):
                    if q in earlier:
                        combine = min if direction else max
                        bounds[direction] = combine(bounds[direction], earlier[q][direction])
                if bounds[0] > bounds[1]:
                    return None
    return {(p, z): tuple(bounds) for p, layer in layers for z, bounds in layer.items()}


def order_windows():
    """Compare the enlarged windows with full propagation through long runs."""
    counts = Counter()
    rng = Random(180562)
    for trial in range(200):
        a, I, J = rng.randrange(1, 5), rng.randrange(4, 8), rng.randrange(48, 84)
        B, C = (I + 1) * a + 3, a + rng.randrange(1, 5)
        p, t = B - 1, rng.randrange(C)
        W, H = p + I * B - rng.randrange(a + 1), t + J * C
        h = []
        for i in range(I):
            z = rng.randrange(a)
            h.append((i, 1, z, (H - z) // a))
        first = rng.randrange(4, J // 3)
        size = rng.randrange(J // 3, J - first)
        if trial % 2:
            # The first gap forces offset >= 1+4a at column 1. The
            # third forces <= 1 at column 2. Both meet a common row.
            offsets = [(0, 1 + 3 * a), (2, 1)]
        else:
            # Offsets 1+i*a realize all columns, with exactly a units
            # of room in each named gap.
            offsets = [(i, 1 + i * a) for i in range(I - 1) if rng.randrange(3)]
        v = [(first, size, p + i * B + gap, 1) for i, gap in offsets]
        x, y = pv._reduce(pv._Axis(W, B, p, tuple(h)), pv._Axis(H, C, t, tuple(v)), a)
        raw = full_bounds(x, y, a)
        layers = pv._layers(x, y, a)
        case = W, H, a, B, C, p, t, h, v
        ok = trial % 2 == 0
        assert (raw is not None) == (layers is not None) == ok, case
        assert pv.complete_projections(*case) == ok, case
        counts["feasible" if ok else "infeasible"] += 1
        if ok:
            explicit = {(P, s.start): (s.low, s.high) for P, layer in layers for s in layer}
            marked = {
                row
                for k in y.marks
                for row in range(max(0, y.at(k)), min(y.length, y.at(k + 1)))
            }
            for (P, z), bounds in raw.items():
                if any(row in marked for row in range(z, z + a)):
                    assert explicit[P, z] == bounds, (case, P, z)
                    counts["selected intervals"] += 1
            counts["omitted slots"] += len(raw) - len(explicit)
    assert counts["omitted slots"] > 0
    return counts


def project_grids():
    counts = Counter()
    for W, H, a, b in (
        (35, 34, 4, 9),
        (75, 76, 6, 13),
        (54, 49, 4, 11),
        (((1 << 902) + 1) * 1027 - 1, 4617, 4, 1027),
    ):
        board = Strip(W, H, a, b, -1)
        layout = nine(board)
        n = board.upper - 1
        assert verify_grids(W, H, a, b, n, layout)
        residues = range(b) if b < 20 else (0, 1, b // 2, b - 1)
        for p, t in product(residues, repeat=2):
            h = tuple(
                ((z.x + b - 1 - p) // b, z.columns, z.y, z.rows) for z in layout if z.w == b
            )
            v = tuple(
                ((z.y + b - 1 - t) // b, z.rows, z.x, z.columns) for z in layout if z.h == b
            )
            assert pv.verify_projections(W, H, a, b, n, p, t, h, v)
            assert not pv.verify_projections(W, H, a, b, n + 1, p, t, h, v)
            assert pv.verify_projections(13 * H + 3, 13 * W + 12, 13 * b, 13 * a, n, t, p, v, h)
            counts["grid projections"] += 1
            counts["original inputs"] += 3
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for check in (exhaustive, repeated, both_reductions, order_windows, project_grids):
        print(check.__name__, dict(check()), flush=True)
