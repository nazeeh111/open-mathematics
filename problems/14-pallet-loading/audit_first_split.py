"""Finite checks of the first-split theorem. Run with assertions enabled.

The exhaustive search needs only the standard library. The geometric tests
use first_split.py and cyclic.py. --reference compares counts and orientations with
the earlier, separately implemented width_threshold.py construction.
--wide also visits every optimum on the 61 by 35 and 64 by 26 boards.
"""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import pairwise


def set_bits(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x -= bit


def exact_layouts(W, long=7):
    """Generate all 3 by long area optima at height 3*long+5 for the tests."""
    H = 3 * long + 5
    assert (W, long) in ((22, 7), (43, 7), (64, 7), (61, 10))
    assert W * H % (3 * long) == 5

    def columns(x, remaining, old):
        residual = [max(0, v - 1) for v in old]
        introduced = []

        def fill(y, k):
            while y < H and old[y]:
                y += 1
            if y == H:
                yield (x + 1, k, tuple(residual)), tuple(introduced)
                return
            if k and x % long == 0:
                yield from fill(y + 1, k - 1)
            for w, h in ((3, long), (long, 3)):
                if x + w > W or y + h > H or any(old[y : y + h]):
                    continue
                residual[y : y + h] = [w - 1] * h
                introduced.append((x, y, x + w, y + h))
                yield from fill(y + h, k)
                introduced.pop()
                residual[y : y + h] = [0] * h

        yield from fill(0, remaining)

    @cache
    def count(x, k, old):
        if x == W:
            return int(k == 0 and not any(old))
        return sum(count(*out) for out, _ in columns(x, k, old))

    def replay(x, k, old):
        if x == W:
            yield ()
        else:
            for out, added in columns(x, k, old):
                if count(*out):
                    for tail in replay(*out):
                        yield added + tail

    initial = (0, 5, (0,) * H)
    total = count(*initial)
    layouts = list(replay(*initial)) if total else []
    assert len(set(layouts)) == len(layouts) == total
    print(
        W, "by", H, ":", total, "area layouts,", count.cache_info().currsize, "states"
    )
    count.cache_clear()
    return layouts


def boxes(tiles, W, H):
    """List every proper, uncut, nonempty box in a tested packing."""

    def intervals(axis, n):
        for start in range(n):
            for end in range(start + 3, n + 1):
                hit = inside = 0
                for i, g in enumerate(tiles):
                    if g[axis] < end and g[axis + 2] > start:
                        hit |= 1 << i
                        if start <= g[axis] and g[axis + 2] <= end:
                            inside |= 1 << i
                if inside:
                    yield start, end, hit, inside

    vertical = list(intervals(1, H))
    for l, r, xhit, xin in intervals(0, W):
        for bottom, top, yhit, yin in vertical:
            full = xin & yin
            if full and full == xhit & yhit and (l, bottom, r, top) != (0, 0, W, H):
                yield full, (l, bottom, r, top)


def catalog(tiles, W, long):
    """List candidates without invoking the split lower bound."""
    H = 3 * long + 5
    area = 3 * long
    unoccupied = {(x, y) for x in range(W) for y in range(H)}
    assert len(tiles) == W * H // area
    for l, b, r, t in tiles:
        assert sorted((r - l, t - b)) == [3, long]
        for x in range(l, r):
            for y in range(b, t):
                unoccupied.remove((x, y))
    assert len(unoccupied) == 5
    cells = sorted(unoccupied)
    candidates = []
    totals = Counter()
    for full, (l, b, r, t) in boxes(tiles, W, H):
        holes = sum(
            1 << j for j, (x, y) in enumerate(cells) if l <= x < r and b <= y < t
        )
        assert (r - l) * (t - b) == area * full.bit_count() + holes.bit_count()
        marks = {cells[j][0] for j in set_bits(holes)}
        if len(marks) > 1:
            assert holes == 31 and b == 0 and t == H and l % area == (W - r) % area == 0
        elif marks:
            x = next(iter(marks))
            actual = sum(x == col for col, _ in cells)
            assert holes.bit_count() == actual
            if actual == 1:
                assert (
                    t - b == 2 * long - 1
                    and (x - l) % area == (r - x - 1) % area == long - 1
                )
            else:
                assert actual == 2 and t - b == 2 * long + 2
                assert (x - l) % area == (r - x - 1) % area == 2 * long
        totals[holes.bit_count()] += 1
        candidates.append((full, holes))
    return candidates, totals


def min_split(tiles, candidates):
    # A set of children covers all tiles. Overlap inside a tile is forbidden
    # by the first mask, and overlap on vacancy cells by the second mask.
    options = [[] for _ in tiles]
    together = [0 for _ in tiles]
    for full, holes in candidates:
        for i in set_bits(full):
            options[i].append((full, holes))
            together[i] |= full
    for choices in options:
        choices.sort(key=lambda c: -c[0].bit_count())
    best = len(tiles)

    def visit(left, used, k):
        nonlocal best
        if not left:
            best = min(best, k)
            return
        if k + 1 >= best:
            return
        # These chosen tiles are pairwise impossible to enclose together.
        bound = k
        pending = left
        while pending:
            i = min(
                set_bits(pending), key=lambda j: (pending & together[j]).bit_count()
            )
            pending &= ~together[i]
            bound += 1
        if bound >= best:
            return
        choices = min(
            (
                [c for c in options[i] if c[0] & left == c[0] and not c[1] & used]
                for i in set_bits(left)
            ),
            key=len,
        )
        for full, holes in choices:
            visit(left ^ full, used | holes, k + 1)

    visit((1 << len(tiles)) - 1, 0, 0)
    return best


def small():
    assert exact_layouts(22) == []
    layouts = exact_layouts(43)
    results = Counter()
    for tiles in layouts:
        candidates, totals = catalog(tiles, 43, 7)
        results[totals[0], totals[1], min_split(tiles, candidates)] += 1
        assert totals[2] == totals[5] == 0
    print("Perfect boxes, one-vacancy boxes, minimum children:", dict(results))
    assert results == Counter({(175, 0, 10): 4, (178, 1, 8): 4, (193, 1, 8): 4})


def wide(W, long):
    """Check each optimum at another width, using reflections to avoid repeated work."""
    H = 3 * long + 5
    layouts = exact_layouts(W, long)

    def canonical(layout):
        return min(
            tuple(
                sorted(
                    (
                        (W - r if horizontal else l),
                        (H - t if vertical else b),
                        (W - l if horizontal else r),
                        (H - b if vertical else t),
                    )
                    for l, b, r, t in layout
                )
            )
            for horizontal in (False, True)
            for vertical in (False, True)
        )

    classes = Counter(canonical(layout) for layout in layouts)
    answer = Counter()
    counts = Counter()
    for layout, multiplicity in classes.items():
        candidates, totals = catalog(layout, W, long)
        for key, n in totals.items():
            counts[key] += multiplicity * n
        ordinary = min_split(layout, candidates)
        # A child containing all five vacancies has at least two marked columns.
        remaining = [c for c in candidates if c[1] != 31]
        no_pair = ordinary if totals[5] == 0 else min_split(layout, remaining)
        answer[ordinary, no_pair] += multiplicity
    print(
        len(classes),
        "reflection classes, (first split, at most one mark per box):",
        dict(answer),
    )
    print(
        "Positive-loss boxes: advance",
        counts[2],
        "return",
        counts[1],
        "smaller full-height box",
        counts[5],
        "whole",
        len(layouts),
    )
    if W == 64:
        assert (counts[2], counts[1], counts[5]) == (120, 512, 360)
        assert answer == Counter(
            {
                (10, 10): 12,
                (12, 12): 12,
                (9, 9): 72,
                (8, 8): 120,
                (11, 11): 32,
                (2, 9): 224,
                (2, 8): 16,
                (2, 11): 108,
                (2, 10): 12,
                (13, 13): 4,
            }
        )
    else:
        assert (counts[2], counts[1], counts[5]) == (0, 8, 0)
        assert answer == Counter({(8, 8): 8, (10, 10): 4})


def sweep(W, H, records):
    """Sweep actual rectangle edges. Check nonoverlap and containment."""
    edges = []
    for l, b, r, t in records:
        assert 0 <= l < r <= W and 0 <= b < t <= H
        edges.extend(((l, 1, b, t), (r, 0, b, t)))
    occupied = set()
    for _, start, b, t in sorted(edges):
        if start:
            assert all(t <= y0 or y1 <= b for y0, y1 in occupied)
            occupied.add((b, t))
        else:
            occupied.remove((b, t))
    assert not occupied


def grids_to_tiles(grids):
    return {
        (g.x + i * g.w, g.y + j * g.h, g.w, g.h)
        for g in grids
        for i in range(g.columns)
        for j in range(g.rows)
    }


def row_graph(W, a, b, d, h, marks, groups):
    """Compute the two row counts from actual boxes and locate all neutral cuts."""
    from collections import defaultdict

    advance = [x for x, sign in marks if sign == 1]
    returns = [x for x, sign in marks if sign == -1]
    assert len(advance) == h and len(returns) == h - 1
    actual = Counter()
    expected = Counter({0: d + h, W: -d - h})
    graph = defaultdict(set)
    return_edges = {}
    mixed_high = Counter()
    high_count = 0
    arcs = 0
    for x in advance:
        expected[x] -= d + 1
        expected[x + 1] += d + 1
    for c in groups:
        l, r = c.x, c.x + c.w
        missing = c.w * c.h - c.count * a * b
        if missing:
            assert missing == 1 and c.h == 2 * b - 1
            (x,) = [x for x in returns if l <= x < r]
            assert x not in return_edges
            return_edges[x] = (l, r)
            continue
        D = sum(g.rows for g in c.grids if g.w == b)
        vertical = sum(g.rows for g in c.grids if g.w == a)
        if vertical and l % a > a - h:
            assert vertical == 1 and l % a == r % a
            high_count += 1
            mixed_high[l % a] += int(D > 0)
        if D:
            assert l % b == r % b and l % b in (0, 1)
            graph[l].add(r)
            graph[r].add(l)
            actual[l] += D
            actual[r] -= D
            arcs += 1
    for x in returns:
        u, v = return_edges.get(x, (x + 1, x))
        expected[u] -= d
        expected[v] += d
    assert actual == expected
    neutral = {x for x in graph if not actual[x]}
    assert neutral.isdisjoint(expected)
    for wall in (0, W):
        seen = set()
        todo = [wall]
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo.extend(graph[x] - seen)
        assert seen == {x for x in graph if x % b == wall % b}
    assert arcs >= len(graph) - 2
    left = return_edges.get(returns[0], (None, None))[0] == advance[0] + 1
    right = return_edges.get(returns[-1], (None, None))[1] == advance[-1]
    assert len(graph) == 4 * h - left - right + len(neutral)
    for phase, n in mixed_high.items():
        assert sum(x % a == phase for x in neutral) >= n
    return len(neutral), high_count


def sharp_graphs():
    """Check the grouped graph and all single-return changes to the split."""
    from first_split import Box, Plan

    cases = graphs = neutral = 0
    for s in range(1, 19):
        for d in (s + 1, 2 * s + 7, 17 * s + 19):
            p = Plan(s, d)
            boxes = [p.box_at(i) for i in range(p.boxes)]
            changes = Counter()
            for box in boxes:
                for g in box.grids:
                    if g.w == p.a:
                        changes[g.x] += g.rows
                        changes[g.x + g.columns * g.w] -= g.rows
            marks = sorted(
                (x, sign)
                for x, sign in changes.items()
                if x % p.b == 0 and 0 < x < p.W and sign
            )
            assert [v for x, v in marks] == [1, -1] * s + [1]
            returns = [c for c in boxes if len(c.grids) == 4]
            for chosen in [(), returns] + [(c,) for c in returns]:
                group = []
                for c in boxes:
                    if c not in chosen:
                        group.append(c)
                    else:
                        for g in c.grids:
                            group.append(
                                Box(g.x, g.y, g.w * g.columns, g.h * g.rows, (g,))
                            )
                z, high_count = row_graph(p.W, p.a, p.b, d, s + 1, marks, group)
                assert high_count == 2 * s - 1 and z >= s - 1
                if not chosen:
                    assert z == s - 1
                graphs += 1
                neutral += z
            cases += 1
    print(cases, "threshold layouts,", graphs, "split checks,", neutral, "neutral cuts")


def regroup(s, d, chosen):
    """Expose the requested returns, using only unions and cuts of existing grids."""
    from cyclic import Grid

    from first_split import Box, Plan

    p = Plan(s, d)
    a, b = p.a, p.b
    group = {}
    for i in range(1, s + 1):
        for name, box in zip(p._names(i), p._stage(i), strict=True):
            j = s + 1 - i if 1 < i < s and name in "FG" else i
            group[name, j] = box

    def pack(*children):
        grids = [g for box in children for g in box.grids]
        l = min(g.x for g in grids)
        r = max(g.x + g.columns * g.w for g in grids)
        y = min(g.y for g in grids)
        top = max(g.y + g.rows * g.h for g in grids)
        assert (r - l) * (top - y) == sum(c.count for c in children) * a * b
        return Box(l, y, r - l, top - y, tuple(grids))

    def single(g):
        return Box(g.x, g.y, g.columns * g.w, g.rows * g.h, (g,))

    def section(c, l, r):
        """Restrict the full horizontal block to this span."""
        assert c.x <= l < r <= c.x + c.w
        assert all(
            g.x == c.x
            and g.w == b
            and g.columns * b == c.w
            and (l - g.x) % b == (r - g.x) % b == 0
            for g in c.grids
        )
        return pack(
            *(single(Grid(l, g.y, b, a, (r - l) // b, g.rows)) for g in c.grids)
        )

    for j in sorted(chosen, reverse=True):
        A = group.pop(("A", j))
        B = group.pop(("B", j))
        E = group.pop(("E", j))
        ll, ur, ul, lr = map(single, E.grids)
        Y = lr.x
        Z = E.x + E.w
        group["top", j] = ur
        group["right", j] = pack(section(A, Y, Z), lr)
        if j > 1:
            prev = group["A", j - 1]
            start = prev.x + prev.w
            group["A", j - 1] = pack(prev, section(A, 0, start))
            group["middle", j] = pack(section(A, start, Y), B, ll)
            assert group["middle", j].w == 2 * a * b
            group["left", j] = pack(group.pop(("C", j)), ul)
        else:
            assert len(chosen) == s and A.y == 0 and A.h == s * a
            (g,) = B.grids
            assert g.rows == 2
            low, high = [single(Grid(g.x, g.y + y, a, b, g.columns, 1)) for y in (0, b)]
            group["middle", j] = pack(section(A, 0, Y), low, ll)
            group["left", j] = ul
            group["old", j] = high
    return list(group.values())


def many_splits():
    """For small s, compare every tile of each proposed split to the original layout."""
    from first_split import Plan

    cases = splits = checks = 0
    for s in range(1, 7):
        for d in (s + 1, 2 * s + 3):
            p = Plan(s, d)
            original = grids_to_tiles(p.grid_at(i) for i in range(p.grids))
            assert len(original) == p.count
            seen = set()
            choices = [[i + 2 for i in set_bits(k)] for k in range(1 << (s - 1))]
            choices.append(list(range(1, s + 1)))
            for selected in choices:
                boxes = regroup(s, d, selected)
                assert len(boxes) == 8 * s + 2 * (1 in selected)
                assert sum(c.count for c in boxes) == p.count
                sweep(p.W, p.H, [(c.x, c.y, c.x + c.w, c.y + c.h) for c in boxes])
                for c in boxes:
                    for g in c.grids:
                        assert c.x <= g.x < g.x + g.columns * g.w <= c.x + c.w
                        assert c.y <= g.y < g.y + g.rows * g.h <= c.y + c.h
                assert grids_to_tiles(g for c in boxes for g in c.grids) == original
                seen.add(tuple(sorted((c.x, c.y, c.w, c.h) for c in boxes)))
                checks += p.count
                splits += 1
            assert len(seen) == len(choices)
            cases += 1
    print(cases, "fixed layouts,", splits, "distinct splits,", checks, "tile positions")


def audit(reference=False):
    from cyclic import Grid

    from first_split import Plan, bounds, verify

    if reference:
        from width_threshold import bounds as width_bounds

    cases = parts = grids = checked = matches = tiles = 0
    for s in range(1, 19):
        for d in (s + 1, 2 * s + 7, 17 * s + 19):
            for t in (0, 1, 2 * s + 7):
                p = Plan(s, d, t, cases % 2 == 1)
                W, H = (p.H, p.W) if p.transpose else (p.W, p.H)
                args = W, H, p.a, p.b
                n = W * H // (p.a * p.b)
                assert W * H - n * p.a * p.b == (s + 1) * p.a - 1
                assert bounds(*args) == (n, p)
                assert verify(*args, n, p) and not verify(*args, n + 1, p)
                group = [p.box_at(i) for i in range(p.boxes)]
                sweep(W, H, [(c.x, c.y, c.x + c.w, c.y + c.h) for c in group])
                flat = [g for c in group for g in c.grids]
                assert len(flat) == 12 * s - 1
                assert len(group) == 8 * s
                assert sum(len(c.grids) == 4 for c in group) == s
                assert flat == [p.grid_at(i) for i in range(p.grids)]
                sweep(
                    W,
                    H,
                    [
                        (g.x, g.y, g.x + g.columns * g.w, g.y + g.rows * g.h)
                        for g in flat
                    ],
                )
                rank = 0
                for c in group:
                    for g in c.grids:
                        assert c.x <= g.x < g.x + g.w * g.columns <= c.x + c.w
                        assert c.y <= g.y < g.y + g.h * g.rows <= c.y + c.h
                        assert (g.w, g.h) in ((p.a, p.b), (p.b, p.a))
                        size = g.rows * g.columns
                        if s <= 3 or rank % 41 == 0:
                            for shift in {0, size // 2, size - 1}:
                                j, i = divmod(shift, g.columns)
                                assert p.tile_at(rank + shift) == Grid(
                                    g.x + i * g.w, g.y + j * g.h, g.w, g.h, 1, 1
                                )
                                checked += 1
                        rank += size
                assert rank == n
                if reference and n <= 20000:
                    value, previous = width_bounds(*args)
                    assert value == n
                    other = [
                        g for i in range(previous.slots) if (g := previous.grid_at(i))
                    ]
                    direct = grids_to_tiles(flat)
                    earlier = grids_to_tiles(other)
                    assert len(direct) == len(earlier) == n
                    assert Counter(t[2:] for t in direct) == Counter(
                        t[2:] for t in earlier
                    )
                    if s == 1:
                        assert direct == earlier
                    else:
                        assert direct != earlier
                    matches += 1
                    tiles += n
                cases += 1
                parts += len(group)
                grids += len(flat)
    print(
        cases, "splits,", parts, "children,", grids, "grids,", checked, "tile lookups"
    )
    if reference:
        print(
            matches,
            "comparisons to the earlier construction,",
            tiles,
            "tiles with matching orientation totals",
        )


def advance_example():
    """Stretch the full column in the opening example. This activates the advance case."""
    from first_split import Plan

    p = Plan(1, 2)
    tiles = sorted(grids_to_tiles(p.grid_at(i) for i in range(p.grids)))
    longer = []
    for left, bottom, w, h in tiles:
        if left <= 15 < left + w:
            starts = [left + j * w for j in range(1 + 21 // w)]
        else:
            starts = [left + 21 * int(left > 15)]
        longer.extend((x, bottom, x + w, bottom + h) for x in starts)
    candidates, kinds = catalog(longer, 64, 7)
    assert len(longer) == 79 and kinds == Counter({0: 414, 1: 2, 2: 1})
    assert min_split(longer, candidates) == 8
    print(
        "Stretched 64 by 26 layout: 414 perfect, 1 advance, 2 return, 1 whole; minimum 8"
    )


def repeated_returns():
    """Check same-side pairs and high-phase children in actual even-band splits."""
    from width_threshold import bounds as earlier_bounds

    from first_split import Box, Plan

    cases = pairs = changes = starts = 0
    for beta in (2, 4, 6, 8):
        for s in range(1, 10):
            a = beta * s + 1
            h = a - s
            for d in (h, 2 * h - 1, 2 * h, 5 * h + 7):
                b = d * a + 1
                N = d + h
                H = beta * b + N * a
                W = ((h + 1) * (a - 1) + (s - 1) * a) * b + 1
                if beta == 2:
                    p = Plan(s, d)
                    groups = [p.box_at(i) for i in range(p.boxes)]
                    left = Counter(c.x for c in groups)
                    grids = [g for c in groups for g in c.grids]
                else:
                    _, old = earlier_bounds(W, H, a, b)
                    grids = [g for i in range(old.slots) if (g := old.grid_at(i))]
                    left = Counter(g.x for g in grids)
                    groups = [
                        Box(g.x, g.y, g.w * g.columns, g.h * g.rows, (g,))
                        for g in grids
                    ]
                assert sum(left.values()) >= (8 * s if beta == 2 else 5 * h - 1 + s - 1)

                edges = {}
                for g in grids:
                    edges.setdefault(g.x, []).append((1, g))
                    edges.setdefault(g.x + g.columns * g.w, []).append((-1, g))
                active = set()
                marks = []
                cuts = []
                previous = None
                for x in sorted(edges):
                    for sign, g in edges[x]:
                        if sign == 1:
                            active.add(g)
                        else:
                            active.remove(g)
                    if x == W:
                        assert not active
                        break
                    vertical = sum(g.rows for g in active if g.w == a)
                    high = [g for g in active if g.w == a and g.x % a > s]
                    if vertical != beta:
                        assert vertical in (beta - 1, beta + 1) and x % b == 0
                        marks.append((x, vertical - beta))
                        previous = None
                        continue
                    assert len(high) <= 1
                    if high:
                        (g,) = high
                        assert g.rows == 1
                        if previous is not None and g.y != previous:
                            assert x % a > s and left[x] > 0 and x % b in (0, 1)
                            cuts.append((x, left[x]))
                        previous = g.y
                    else:
                        previous = None
                assert [j for _, j in marks] == [1, -1] * (h - 1) + [1]
                _, high_count = row_graph(W, a, b, d, h, marks, groups)
                assert high_count >= h - 1 + s - 1
                sides = []
                for x, j in marks:
                    if j == 1:
                        continue
                    group = sorted(
                        (g for g in grids if g.x <= x < g.x + g.columns * g.w),
                        key=lambda g: g.y,
                    )
                    (high,) = [g for g in group if g.w == a and g.x % a > s]
                    pos = 0
                    gaps = []
                    for g in group:
                        if g.y != pos:
                            assert g.y == pos + 1
                            gaps.append(pos)
                        pos = g.y + g.h * g.rows
                    if pos != H:
                        assert pos == H - 1
                        gaps.append(pos)
                    (gap,) = gaps
                    sides.append((x, gap < high.y))
                repeats = 0
                for (l, u), (r, v) in pairwise(sides):
                    if u == v:
                        repeats += 1
                        inside = [n for x, n in cuts if l < x < r]
                        assert sum(inside) >= 2
                        changes += len(inside)
                        starts += sum(inside)
                assert repeats == s - 1
                pairs += repeats
                cases += 1
    print(
        cases,
        "even-band layouts,",
        pairs,
        "same-side pairs,",
        changes,
        "level changes,",
        starts,
        "additional starts at those cuts",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the independent audit")
    parser = ArgumentParser()
    parser.add_argument("--reference", action="store_true")
    parser.add_argument("--wide", action="store_true")
    args = parser.parse_args()
    small()
    sharp_graphs()
    many_splits()
    advance_example()
    if args.reference:
        repeated_returns()
    if args.wide:
        wide(61, 10)
        wide(64, 7)
    audit(args.reference)
