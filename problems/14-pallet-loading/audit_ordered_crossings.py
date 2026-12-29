"""Finite exact checks for Ordered crossings and a quadratic obstruction.

Run with python3 -B audit_ordered_crossings.py. Only the standard library is
needed. The audit expands small examples. It is not the polynomial-time
verifier or the fixed-dimensional counting algorithm from the paper.

Rows and positions are zero-based here. Table columns are stored as vectors
in top-to-bottom order. All tests use integers or exact fractions.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import ceil, comb, gcd
from typing import NamedTuple


class Block(NamedTuple):
    start: int
    levels: tuple
    increments: tuple
    finish: int  # number of rows in the finishing suffix


def overlapping(z, q):
    """Generate the full active intervals, including zero increments."""
    assert q >= z >= 2
    rows = (
        [("P", j, t) for j in reversed(range(z)) for t in range(1, j + 1)]
        + [("B", j, 0) for j in reversed(range(z - 1))]
        + [("D", j, t) for j in reversed(range(z)) for t in range(j + 2, q + 1)]
    )
    assert len(rows) == q*z - 1
    for k in range(z):
        active, levels, increments = [], [], []
        for i, (group, j, t) in enumerate(rows):
            if (group == "P" and j > k) or (group == "D" and j < k):
                continue
            active.append(i)
            if group == "B":
                levels.append(k + 1)
                increments.append((z - k - 1)*(j == k) + k*(j == k - 1))
            else:
                levels.append(t if j == k else k + 2*(group == "D"))
                increments.append(z if j == k else 0)
        assert active == list(range(active[0], active[-1] + 1))
        finish = len(active) if k == z - 1 else q - k - 1
        yield Block(active[0], tuple(levels), tuple(increments), finish)


def translated(r, z, spacing):
    """Compute actual interval intersections, from the rightmost block."""
    for k in reversed(range(z)):
        start, end = k*r, (k + 1)*r
        left, right = start//z, (end - 1)//z
        rows = range(left, right + 1)
        before = [max(0, (i + 1)*z - end) for i in rows]
        after = [min(z, (i + 1)*z - start) for i in rows]
        increments = tuple(v-u for v, u in zip(after, before))
        levels = [1]
        for v, u in zip(after, before[1:]):
            levels.append(levels[-1] + ceil(Fraction(v-u, spacing)))
        yield Block(left, tuple(levels), increments, after.count(z))


def check_translates(stats):
    """Compare every cut list, the grouped maximum and the block levels."""
    spacings = (Fraction(2, 5), Fraction(5, 7), 1, Fraction(4, 3), Fraction(7, 3), 9)
    for r in range(2, 21):
        for z in range(1, r):
            length = r-z
            for spacing in spacings:
                def cost(t):
                    return ceil(Fraction(t, spacing))

                direct = []
                for shift in range(z):
                    cuts = [0, *range(shift or z, length, z), length]
                    direct.append(sum(cost(b-a) for a, b in zip(cuts, cuts[1:])))
                limits = []
                for full in {length//z, length//z-1}:
                    rest = length - z*full
                    lo, hi = max(0, rest-z+1), min(length, z-1, rest)
                    if full < 0 or lo > hi:
                        continue
                    total = sum(cost(i)+cost(rest-i) for i in range(lo, hi+1))
                    extra = total > (hi-lo+1)*cost(rest)
                    limits.append(full*cost(z) + cost(rest) + extra)
                assert max(limits) == max(direct)
                for k, block in zip(reversed(range(z)), translated(r, z, spacing)):
                    assert block.levels[-1] == 1 + direct[(-k*r) % z]
                stats["translate maximum checks"] += 1


def assemble(r, z, q, spacing, blocks):
    """Replay all three parts of each block and check its hypotheses."""
    columns, history = [], []
    levels, offsets = [0]*r, [0]*r
    top = bottom = r
    for start, steps, increments, finish in blocks:
        if any(type(n) is not int for n in steps + increments):
            raise ValueError("integer levels and increments required")
        size = len(steps)
        assert 0 <= start <= top and start + size == bottom
        assert size == len(increments) and 0 <= finish <= size
        assert min(increments) >= 0 and sum(increments) == r
        entering = levels[start:bottom]
        before = offsets[start:bottom]
        after = [u+c for u, c in zip(before, increments)]
        history.append((tuple(before), tuple(after)))
        labels = list(zip(entering, before))
        assert labels == sorted(labels)
        assert max(after) <= z and all(v == z for v in after[size-finish:])
        assert all(d < s <= q for d, s in zip(entering, steps))
        for i in range(size-1):
            assert steps[i] <= steps[i+1]
            assert (steps[i+1]-steps[i])*spacing >= after[i] - before[i+1]
            assert spacing >= z or before[i] <= before[i+1]

        for level in sorted(set(entering), reverse=True):
            for w in range(level+1, q+1):
                for i in range(size):
                    if entering[i] == level and w < steps[i]:
                        col = [0]*r
                        col[start+i] = r
                        columns.append(col)
        partial = 0
        for i in range(size-1):
            partial += increments[i]
            col = [0]*r
            col[start+i:start+i+2] = [r-partial, partial]
            columns.append(col)
        for w in range(1, q+1):
            for i in range(size-finish, size):
                if steps[i] < w:
                    col = [0]*r
                    col[start+i] = r
                    columns.append(col)
        offsets[start:bottom] = after
        levels[start:bottom] = list(steps[:size-finish]) + [q]*finish
        top, bottom = start, bottom-finish
    assert bottom == 0 and offsets == [z]*r and levels == [q]*r
    assert len(columns) == q*r - z
    return columns, history


def ordered(paths):
    return all(all(a < b for a, b in zip(path, path[1:])) for path in paths)


def ranks(paths):
    """Strict order can be tested by matching sorted ranks at every stage."""
    return list(zip(*(sorted(column) for column in zip(*paths))))


def transpose(paths, sign):
    """A path uses flat slots in layer order. Match the other system."""
    y, x = len(paths), len(paths[0])
    stages = [[] for _ in range(y)]
    for path in paths:
        for i, slot in enumerate(path):
            layer, t = divmod(slot, y)
            j, u = (t, i) if sign == 1 else (y-1-t, x-1-i)
            stages[j].append(layer*x + u)
    assert all(len(stage) == x for stage in stages)
    return list(zip(*(sorted(stage) for stage in stages)))


def complement(paths, q):
    slots = range(q*len(paths))
    answer = []
    for path in paths:
        used = set(path)
        answer.append(tuple(slot for slot in slots if slot not in used))
    return answer


def small_arrays(stats):
    """Exhaust path multisets in small dimensions, checking both orders."""
    for q in range(2, 5):
        for y in range(1, 4):
            for x in range(y, q*y+2):
                if comb(comb(q*y, x)+y-1, y) > 25000:
                    continue
                for sign in (-1, 1):
                    stats["array parameter and sign cases"] += 1
                    exists = False
                    choices = combinations(range(q*y), x)
                    for paths in combinations_with_replacement(choices, y):
                        stats["first-system path multisets"] += 1
                        hits = Counter(p % y for path in paths for p in path)
                        if any(hits[j] != x for j in range(y)):
                            continue
                        stats["multisets with both margins"] += 1
                        valid = ordered(transpose(paths, sign))
                        exists |= valid
                        if 0 < q*y-x < y:
                            skips = complement(paths, q)
                            assert valid == ordered(transpose(skips, -sign))
                            assert ranks(complement(ranks(skips), q)) == ranks(paths)
                            stats["complements and inverse checks"] += 1
                    assert exists == (x*x + y*y - q*x*y <= gcd(x, y)**2)


class Cell(NamedTuple):
    t: int
    h: int
    level: int
    above: int


def inspect_table(r, z, q, spacing, columns, stats):
    """Compute labels from scratch, even off the supports of columns."""
    prefixes, left = [0]*r, [(0, 0)]*r
    numerator, denominator = spacing.numerator, spacing.denominator
    cells, paths = [], [[] for _ in range(r)]
    for column in columns:
        assert len(column) == r and sum(column) == r
        above = level = offset = 0
        current = []
        for i, t in enumerate(column):
            assert type(t) is int and t >= 0
            h = prefixes[i] + above + t
            new = (h+r-1)//r
            f = new*r-h
            assert 0 <= f <= z and 0 <= new <= q+1
            assert left[i][0] <= new and left[i][1] <= f
            assert level <= new and (new-level)*numerator >= (offset-f)*denominator
            if t:
                assert 1 <= new <= q
                paths[i].extend(range(new*r-above-t, new*r-above))
            current.append(Cell(t, h, new, above))
            prefixes[i] += t
            above += t
            level, offset = left[i] = (new, f)
        cells.append(current)
    assert prefixes == [q*r-z]*r
    assert ordered(paths) and ordered(transpose(paths, -1))
    stats["table cells including zeros"] += r*len(columns)
    return cells, paths


class Board(NamedTuple):
    a: int
    b: int
    r: int  # capital R in the paper
    t: int  # capital T in the paper
    Z: int
    d: int = 1
    m: int = 1
    n: int = 1

    def parameters(self):
        a, b, r, t, Z, d, m, n = self
        p, q, e = a*b, (t+r-1)//r, a*m-b*n
        z = q*r-t
        W = (q+1)*p - (r+t)*d*Z - d*r
        H = r*a*m + t*b*n
        count, waste = divmod(W*H - d*e*r*t, p)
        assert not waste and min(W, H) >= max(a, b) and count > 0
        assert gcd(a, b) == gcd(r, t) == 1 and 2 <= r < t
        assert e > 0 and r*m < b and t*n < a
        assert d*r+e*t <= a and d*t+e*r <= b
        assert 0 < Z < p and Z % a == (Z+1) % b == 0 and d*r*(Z+1) < p
        assert ((-W) % a, (-H) % a, W % b, H % b) == (d*r, e*t, d*t, e*r)
        assert H*pow(a, -1, b) % b == r*m and H*pow(b, -1, a) % a == t*n
        return W, H, count, q, z, Fraction(p, d*Z)-r


def large_spacing(r, z, q):
    t = q*r-z
    e, length = r+z+1, 2*(r+t)+1
    b = length*e+1
    return Board(b+e, b, r, t, length*(b+e))


def rectangles(board, cells):
    """Yield left, right, bottom, height, tile width (zero for a gap)."""
    a, b, r, t, Z, d, m, n = board
    W = board.parameters()[0]
    M, C = a*m, b*n
    col_start, col_lengths = [0]*t, [0]*t
    for i in range(r):
        row_start = row_length = prefix = 0
        base = (r-1-i)*M
        for j, column in enumerate(cells):
            amount, h, level, above = column[i]
            y = level*a*b - h*d*Z - d*above
            x = y - d*amount
            # Compare the run sums with the two indexing formulas.
            row_length += x-row_start
            col_lengths[j] += y-col_start[j]
            assert row_length == x-d*prefix
            assert col_lengths[j] == y+d*above
            prefix += amount
            yield row_start, x, base+j*C, M, b
            yield col_start[j], y, base+M+j*C, C, a
            if amount:
                yield x, y, base+(j+1)*C, M-C, 0
            row_start, col_start[j] = y, x
        assert row_length + W-row_start == W-d*t
        yield row_start, W, base+t*C, M, b
    for j in range(t):
        assert col_lengths[j] + W-col_start[j] == W+d*r
        yield col_start[j], W, j*C, C, a


def check_geometry(board, cells, stats):
    """Partition every open vertical slab into exact intervals."""
    W, H, count, _, _, _ = board.parameters()
    area = board.a*board.b
    events = defaultdict(list)
    grids = gaps = tiles = loss = 0
    for left, right, bottom, height, width in rectangles(board, cells):
        assert 0 <= left <= right <= W and 0 <= bottom < bottom + height <= H
        if width:
            stats["run prefix counts"] += 1
        if left == right:
            assert width
            continue
        events[left].append((1, bottom, bottom+height))
        events[right].append((-1, bottom, bottom+height))
        if width:
            assert (right-left) % width == 0 and height % (area//width) == 0
            grids += 1
            tiles += (right-left)*height//area
        else:
            gaps += 1
            loss += (right-left)*height
    assert tiles == count and tiles*area+loss == W*H

    active = set()
    assert min(events) == 0 and max(events) == W
    for x in sorted(events):
        for change, bottom, top in sorted(events[x]):
            if change < 0:
                active.remove((bottom, top))
            else:
                assert (bottom, top) not in active
                active.add((bottom, top))
        if x < W:
            end = 0
            for bottom, end_next in sorted(active):
                assert end == bottom
                end = end_next
            assert end == H
            stats["vertical slabs"] += 1
    assert not active
    stats["grid rectangles"] += grids
    stats["gap rectangles"] += gaps
    stats["tiles in swept grids"] += tiles
    return grids, gaps, tiles


def check_example(blocks, history, paths, counts):
    # Check one-based active ranges, levels, increments and entering offsets.
    assert [(b.start+1, b.start+len(b.levels), b.levels, b.increments, before)
            for b, (before, _) in zip(blocks, history)] == [
        (4, 8, (1, 1, 2, 2, 3), (0, 2, 0, 3, 3), (0, 0, 0, 0, 0)),
        (3, 6, (1, 2, 2, 3), (3, 1, 1, 3), (0, 0, 2, 0)),
        (1, 5, (1, 2, 2, 3, 3), (3, 3, 0, 2, 0), (0, 0, 3, 1, 3)),
    ]
    assert history[1][1][1] == 1 < 2 == history[1][0][2]
    assert counts == (121, 30, 32777)
    # The first complement gives exactly the three paths in the figure.
    second = transpose(complement(paths, 3), 1)
    assert ordered(second) and sorted(complement(second, 3)) == [(2,), (4,), (6,)]
    third = transpose(complement(second, 3), -1)
    assert third == [(0, 1, 2)]
    # Starting at the same terminal dimensions with the other sign gives
    # the ordered counts in the final section. This checks only the arrays.
    sign = 1
    for x, y in ((8, 3), (21, 8), (55, 21)):
        third = complement(transpose(third, sign), 3)
        sign = -sign
        assert (len(third[0]), len(third)) == (x, y)
        assert ordered(third) and ordered(transpose(third, sign))
    # The middle translated block for this same board would need level 4.
    translated_block = list(translated(8, 3, 3))[1]
    assert translated_block == Block(2, (1, 2, 3, 4), (1, 3, 3, 1), 3)


def check_prefixes(board, cells):
    """Recompute the event table from the 13 actual grids and four gaps."""
    a, b, r, t, Z, d, m, _ = board
    assert board.parameters()[:3] == (870, 650, 930)
    runs = list(rectangles(board, cells))
    assert sum(bool(width) and left < right for left, right, _, _, width in runs) == 13
    gaps = sorted((x, y, base, h) for x, y, base, h, width in runs if not width)
    assert gaps == [
        (224, 228, 128, 5), (416, 418, 389, 5), (452, 454, 256, 5), (642, 646, 517, 5)
    ]
    events = defaultdict(list)
    for left, right, _, _ in gaps:
        for x in range(left, right):
            count = sum(h//a for l, u, _, h, w in runs if l <= x < u and w == b)
            assert r*m-count == 7
            i, j = x % b, (-1-x) % a
            h = i+j+1
            level, remainder = divmod(x+h*Z+j+1, a*b)
            assert not remainder
            events[(level, h, x-i, x+j+1)].append((i, j))
    p, q, trace = [0]*(d*t), [0]*(d*r), []
    for event, entries in sorted(events.items(), key=lambda pair: pair[0][2]):
        for i, j in entries:
            p[i] += 1
            q[j] += 1
        trace.append((event, tuple(p), tuple(q)))
    assert trace == [
        ((1, 4, 224, 228), (1, 1, 1, 1, 0, 0), (1, 1, 1, 1)),
        ((1, 2, 416, 418), (2, 2, 1, 1, 0, 0), (2, 2, 1, 1)),
        ((2, 8, 448, 456), (2, 2, 1, 1, 1, 1), (2, 2, 2, 2)),
        ((2, 6, 640, 646), (2, 2, 2, 2, 2, 2), (3, 3, 3, 3)),
    ]


def audit():
    stats = Counter()
    small_arrays(stats)
    check_translates(stats)
    bad = [Block(0, (1, 2, 3), (Fraction(1, 2), Fraction(3, 2), 1), 0),
           Block(0, (4, 5, 6), (Fraction(3, 2), Fraction(1, 2), 1), 3)]
    try:
        assemble(3, 2, 6, 2, bad)
    except ValueError as error:
        assert str(error) == "integer levels and increments required"
    else:
        raise AssertionError("fractional increments were accepted")

    for z in range(2, 9):
        for q in range(z, z+3):
            r = q*z-1
            board = large_spacing(r, z, q)
            W, H, count, _, _, spacing = board.parameters()
            assert spacing >= z
            blocks = list(overlapping(z, q))
            columns, history = assemble(r, z, q, z, blocks)
            for k in range(1, z-1):
                # B_k follows all active P rows and z-2-k other B rows.
                i = k*(k+1)//2 + z-2-k
                before, after = history[k]
                assert after[i]+1 == before[i+1] == z-k
                stats["strict middle comparisons"] += 1
            cells, paths = inspect_table(r, z, q, z, columns, stats)
            counts = check_geometry(board, cells, stats)
            stats["overlapping tables and boards"] += 1
            if q == z == 3:
                assert (W, H, count) == (811117, 20657, 32777)
                check_example(blocks, history, paths, counts)
    bad_board = large_spacing(11, 4, 3)
    W, H, count, q, z, spacing = bad_board.parameters()
    assert (W, H, count, bad_board.a, bad_board.b) == (2557713, 52056, 78184, 1313, 1297)
    assert spacing >= z and 2*11*(bad_board.a-bad_board.b) < bad_board.b
    assert 11**2 - bad_board.t*z == 5

    def check_translate(board):
        _, _, _, q, z, spacing = board.parameters()
        r = board.r
        blocks = list(translated(r, z, spacing))
        columns, _ = assemble(r, z, q, spacing, blocks)
        cells, _ = inspect_table(r, z, q, spacing, columns, stats)
        check_geometry(board, cells, stats)
        stats["translated tables and boards"] += 1
        return cells

    # A tie modulo a, two different multiplicities, and d > 1.
    tie = Board(19, 32, 2, 3, 95, 2, 7, 4)
    check_prefixes(tie, check_translate(tie))
    assert Board(109, 102, 3, 4, 3161).parameters() == (
        11224, 735, 742, 2, 2, Fraction(15, 29))
    assert Board(151, 144, 3, 7, 6191).parameters() == (
        25063, 1461, 1684, 3, 2, Fraction(21, 41))
    for r in range(2, 15):
        for z in range(1, r):
            if gcd(r, z) > 1:
                continue
            check_translate(large_spacing(r, z, 2 + (r-2)//z))
            for N in (1, 2, 3):
                q = 1 + N*(r-z)
                t, e = q*r-z, N*r+1
                c = 2*(r+t)+1
                b = e*c-r
                board = Board(b+e, b, r, t, (b+e)*(N*c-1))
                spacing = board.parameters()[-1]
                assert N*spacing >= 1 and (N*z-1)*spacing < z
                check_translate(board)

    # At large sizes use only the arithmetic of the threshold, never a table.
    for bits in (2, 12, 63, 160, 500):
        z = 1 << bits
        for q in (z-1, z, z+1):
            r = q*z-1
            board = large_spacing(r, z, q)
            _, _, _, actual_q, actual_z, spacing = board.parameters()
            assert (actual_q, actual_z) == (q, z) and spacing >= z
            assert 2*r*(board.a-board.b) < board.b
            assert r*r-board.t*z == z*(z-q)+1
            assert (r*r-board.t*z <= 1) == (q >= z)
            stats["large arithmetic cases"] += 1
    return stats


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all audit assertions are active.")
    for key, total in sorted(audit().items()):
        print(f"{key}: {total}")
