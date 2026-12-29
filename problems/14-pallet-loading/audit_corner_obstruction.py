"""Replay the obstruction in tight-corners.tex with integer arithmetic.

By default the construction, slab sweep and residue tests are self-contained.
Pass --project to compare the same blocks to the existing paired-strip reader
in coordinated.py. All inputs here are already normalized and use the axes
of the theorem. Block and grid coordinates start at zero.
"""
from collections import Counter
from math import gcd
from typing import NamedTuple


def _require(ok, reason):
    if not ok:
        raise AssertionError(reason)


def instance(m, J, L):
    """Board in the separation theorem, with the width first."""
    _require(type(m) is int and m >= 7 and m % 2 == 1, "expected odd m >= 7")
    _require(all(type(i) is int and i >= 0 for i in (J, L)), "invalid periods")
    a = m * m - 4
    b = 2 * a + 1
    T = (b - 2 * m) * a + 2 * b
    return T + J * a * b, T + L * a * b, a, b


def verify_obstruction(W, H, a, b, requested, m):
    """Certify a YES in the theorem's attainment range without listing steps.

    The only witness is m. False is inconclusive for unrestricted packings.
    """
    if not all(type(x) is int and x > 0 for x in (W, H, a, b, requested, m)):
        return False
    if m < 7 or m % 2 == 0 or a != m*m - 4 or b != 2*a + 1:
        return False
    T = (b - 2*m)*a + 2*b
    J, r = divmod(W - T, a*b)
    L, s = divmod(H - T, a*b)
    return r == s == 0 and J >= 7*m + 15 and L >= 2 and requested <= W*H // (a*b)


class Grid(NamedTuple):
    x: int
    y: int
    w: int
    h: int
    columns: int
    rows: int


def obstruction_block(m, J, L, j):
    """Return one step, or the final cap for j = m + 2, in constant many grids.

    Build both halves from the *outside* to the gap. At the two exchanges
    the vertical positions change but the row phases stay fixed. All widths
    in a free band are expressed as nonnegative sums of a and b.
    """
    W, H, a, b = instance(m, J, L)
    _require(J >= 7*m + 15 and L >= 2, "outside the attainment range")
    _require(type(j) is int and 0 <= j <= m + 2, "invalid block index")
    P = a*b
    base = 7*P*j
    grids = []

    def band(x1, x2, y, height, width=None):
        if not height or x1 == x2:
            return
        lo, hi = sorted((x1, x2))
        if width is None:
            _require(hi - lo >= P and height % P == 0, "bad free band")
            split = hi - b*((hi-lo) % a)  # b = 1 mod a
            _require(split >= lo, "negative coefficient")
            band(lo, split, y, height, a)
            band(split, hi, y, height, b)
            return
        h = P // width
        _require(height > 0 and height % h == (hi-lo) % width == 0, "invalid band")
        grids.append(Grid(lo, y, width, h, (hi-lo)//width, height//h))

    if j == m + 2:
        bh, ah = a*(b-2*m), 2*b
        band(base+m, W, 0, bh, b)
        band(base+2, W, bh, ah, a)
        band(base, W, bh+ah, H-bh-ah)
        return tuple(grids), ()

    # Determine the next pair of consecutive ends from the two column lists.
    start = (0, 2, 4)[j] if j < 3 else (j-2)*m
    cb, ib = divmod(start, m)
    ca = min(2, start//2)
    ia = start - 2*ca
    d = min(m-ib, (2 if ca < 2 else a)-ia)
    _require(d > 0, "empty piece")

    def meeting(b_phase):
        return b_phase + b*((ca - b_phase) % a)

    def rows(offset):
        def stack(z, pos):
            w = P // z
            inverse = pow(w, -1, z)
            return tuple(w*(n*inverse % z) for n in (H-pos, pos))
        return stack(b, ib+offset) + stack(a, ia+offset)

    before, after = rows(0), rows(d)
    Z = max(before[0]+before[2], after[0]+after[2]+d)
    x = base + 3*P + meeting(cb)

    def half(anchor, exchange, free_exchange, stack, total):
        # u,v are the early and late type-b heights, w,z the type-a ones.
        u, v, w, z = stack
        early = total - u - w
        late = H - total - v - z
        _require(min(early, late) >= 0, "no room for free height")
        band(anchor+cb, x, 0, u, b)
        band(anchor+ca, exchange, u+v, w, a)
        band(exchange, x, u, w, a)
        band(anchor+cb+1, exchange, u, v, b)
        band(exchange, free_exchange, u+w, v, b)
        band(free_exchange, x+1, total, v, b)
        band(anchor+ca+1, free_exchange, u+w+v, z, a)
        band(free_exchange, x+1, total+v, z, a)
        band(anchor, free_exchange, u+w+v+z, early)
        band(free_exchange, x, u+w, early)
        band(anchor, x+1, H-late, late)

    swap = base + meeting(cb+1)
    half(base, swap, x+1-2*P, before, Z)
    half(base+7*P, swap+6*P, x+1+P, after, Z-d)
    return tuple(grids), ((x, Z-d, 1, d),)


def _partition(left, right, height, boxes):
    """Every open vertical slab must be covered exactly once."""
    events = {}
    for x, y, w, h in boxes:
        _require(all(type(n) is int for n in (x, y, w, h)), "nonintegral box")
        _require(left <= x < x + w <= right and 0 <= y < y + h <= height,
                 "empty or misplaced box")
        events.setdefault(x, []).append((1, y, y + h))
        events.setdefault(x + w, []).append((-1, y, y + h))
    _require(bool(events) and min(events) == left and max(events) == right,
             "slab endpoints missing")
    active = set()
    for x in sorted(events):
        for sign, lo, hi in sorted(events[x]):
            if sign == -1:
                _require((lo, hi) in active, "unmatched end")
                active.remove((lo, hi))
            else:
                _require((lo, hi) not in active, "duplicate box")
                active.add((lo, hi))
        top = 0
        for lo, hi in sorted(active):
            _require(lo == top, "hole or overlap")
            top = hi
        _require(top == (0 if x == right else height), "wrong covered height")


def _grid_boxes(grids, a, b):
    boxes = []
    for g in grids:
        _require(all(type(n) is int for n in (g.w, g.h, g.columns, g.rows)),
                 "invalid grid data")
        _require((g.w, g.h) in ((a, b), (b, a)), "wrong tile")
        _require(g.columns > 0 and g.rows > 0, "empty grid")
        boxes.append((g.x, g.y, g.w * g.columns, g.h * g.rows))
    return boxes


def _signature(grids):
    """Compare the orientation and row and column counts as well as the footprint."""
    return sorted((g.x, g.y, g.w, g.h, g.columns, g.rows) for g in grids)


def _end(m, j):
    # Ends numbered from zero, including the initial position.
    return 2 * j if j <= 2 else m * (j - 2)


def _profile(m, H, a, b, offset):
    """At a column boundary, use the new phase for the entire row group."""
    cb, ib = divmod(offset, m)
    ca = min(offset // 2, 2)
    ia = offset - 2 * ca
    # a^(-1) = -2 mod b and b^(-1) = 1 mod a.
    bands = [
        (cb, a * ((-2 * (H - ib)) % b)),
        (cb + 1, a * ((-2 * ib) % b)),
        (ca, b * ((H - ia) % a)),
        (ca + 1, b * (ia % a)),
    ]
    free = H - sum(h for _, h in bands)
    _require(free >= 0 and free % (a * b) == 0, "invalid free height")
    return bands + [(0, free)]


def _expected_gap(m, H, a, b, anchor, start, stop):
    """Derive the physical hole without using the project's step arithmetic."""
    cb = start // m
    ca = min(start // 2, 2)
    phase = ca + a * ((-2 * (cb - ca)) % b)

    def early(pos):
        # On the right use the old column through its endpoint.
        eb = (-2 * (H - pos + cb * m)) % b
        ea = (H - pos + 2 * ca) % a
        return a * eb + b * ea

    d = stop - start
    top = max(early(start), early(stop) + d)
    return anchor + 3 * a * b + phase, top - d, 1, d


def check_block(m, W, H, j, grids, holes):
    """Check one physical block by closing its two staggered boundaries.

    Each grid supplies integer attributes x,y,w,h,columns,rows. A hole is
    given as x,y,width,height. The index m+2 denotes the final cap.
    """
    a, b = instance(m, 0, 0)[2:]
    P = a * b
    _require(type(j) is int and 0 <= j <= m + 2, "invalid index")
    left = 7 * P * j
    start = _end(m, j)
    boxes = _grid_boxes(grids, a, b)

    def close(offset, base, outgoing):
        y = 0
        for phase, h in _profile(m, H, a, b, offset):
            x = base + phase if outgoing else base
            w = b - phase if outgoing else phase
            if h and w:
                boxes.append((x, y, w, h))
            y += h
        _require(y == H, "incomplete profile")

    close(start, left, False)
    if j < m + 2:
        stop = _end(m, j + 1)
        expected = _expected_gap(m, H, a, b, left, start, stop)
        _require(tuple(holes) == (expected,), "incorrect hole")
        boxes.append(expected)
        close(stop, left + 7 * P, True)
        right = left + 7 * P + b
        _require(right <= W, "insufficient width at output")
    else:
        _require(not holes, "hole in cap")
        right = W
    _partition(left, right, H, boxes)


def _residue_check(m, a, b):
    """Enumerate the child bounds for each inherited residue on small cases."""
    K = m * m
    candidates = []
    for z, r in ((a, 2), (b, m)):
        possible = set()
        for sign in (1, -1):
            u = (sign * r) % z
            survivors = set()
            for v in range(z):
                lower = min(u * v, (z - u) * (z - v))
                for k in range(lower or z, K + 1, z):
                    possible.add(k)
                    if k == K:
                        survivors.add(v)
            _require(survivors == {u}, "residue not inherited by the survivor")
        candidates.append(possible)
    common = set.intersection(*candidates)
    _require(K in common and all(k % m == 0 for k in common), "lost divisibility")
    allowed = {k for k in common if k <= K - m}
    _require(all(k % 2 == 0 for k in allowed), "odd piece in a proper split")
    # Unbounded repetitions permit more combinations than the actual rule.
    sums = {0}
    for k in range(1, K + 1):
        if any(k - x in sums for x in allowed):
            sums.add(k)
    _require(K not in sums, "residue test admits a split")


def _must_reject(fn, *args):
    try:
        fn(*args)
    except AssertionError:
        return
    raise AssertionError("accepted deliberately corrupted data")


def _case(m, J, L, full, stats, project):
    args = instance(m, J, L)
    W, H, a, b = args
    K = m * m
    n, waste = divmod(W * H, a * b)
    _require(gcd(a, b) == 1 and waste == K and K < b - m and K - m < a - 2,
             "incorrect instance")
    _require((W % a, H % a, W % b, H % b) == (2, 2, m, m), "wrong residues")
    _require(verify_obstruction(*args, n, m) and not verify_obstruction(*args, n+1, m),
             "wrong acceptance boundary")
    if project:
        from coordinated import paired_strip, reconstruct, verify_paired
        plan = paired_strip(*args)
        _require(plan is not None and not plan.flipped and plan.steps == m + 2
                 and plan.blocks == m + 3 and plan.count == n, "wrong schedule")
        _require(verify_paired(*args, n, plan) and not verify_paired(*args, n+1, plan),
                 "wrong project acceptance boundary")
    indices = range(m + 3) if full else (0, 1, 2, 3, m // 2, m, m + 1, m + 2)
    grids, holes = [], []
    for j in indices:
        group, blank = obstruction_block(m, J, L, j)
        _require(len(group) <= (4 if j == m + 2 else 28), "too many grids")
        check_block(m, W, H, j, group, blank)
        if project:
            other, gaps = plan.block(j)
            _require(blank == gaps and _signature(group) == _signature(other),
                     "different indexed blocks")
            stats["project_blocks"] += 1
        stats["full_blocks" if full else "sampled_blocks"] += 1
        if full:
            grids.extend(group)
            holes.extend(blank)
        if m == 7 and j == 0:
            _must_reject(check_block, m, W, H, j, group, ())
            _must_reject(check_block, m, W, H, j, group[1:], blank)
            _must_reject(check_block, m, W, H, j, group + group[:1], blank)
            stats["corruptions"] += 3
    if full:
        _residue_check(m, a, b)
        if project:
            other, gaps = reconstruct(*args)
            _require(tuple(holes) == gaps and _signature(grids) == _signature(other),
                     "different reconstructions")
        _require(sum(z.columns * z.rows for z in grids) == n, "wrong grid count")
        _require(len(holes) == m + 2 and sum(w*h for _, _, w, h in holes) == K,
                 "wrong vacancy area")
        _require(max(w*h for _, _, w, h in holes) <= m, "oversize hole")
        _partition(0, W, H, _grid_boxes(grids, a, b) + holes)
        stats["full_boards"] += 1
        stats["full_grids"] += len(grids)
        stats["full_holes"] += len(holes)
        if m == 7 and L == 2:
            _require((W, H, n, len(grids), len(holes))
                     == (265727, 11837, 768110, 155, 9), "example changed")
    else:
        stats["sampled_boards"] += 1


def audit(*, project=False):
    stats = Counter()
    for m in range(7, 50, 2):
        _case(m, 7 * m + 15, 2, True, stats, project)
        _case(m, 20 * m, 20 * m, True, stats, project)
    for k in (60, 180, 500):
        m = 2**k + 1
        _case(m, 7 * m + 15, 2, False, stats, project)
        _case(m, 20 * m, 20 * m, False, stats, project)
    return dict(sorted(stats.items()))


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--project", action="store_true", help="compare with coordinated.py")
    print(audit(project=parser.parse_args().project))
