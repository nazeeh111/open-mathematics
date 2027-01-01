"""Check phase strands against unit cells and every small interleaving."""

from collections import Counter
from itertools import combinations
from random import Random

from waste_kernel import Grid, Instance, normalize

from extract_strands import extract
from phase_strands import Layout, encode, read, verify


def expect(t, *context):
    if not t:
        raise ArithmeticError(context)


def brute(z, records):
    """Enumerate every order at every unit column. Only for small inputs."""
    sides = {"A": (z.b, z.a), "B": (z.a, z.b), "V": (0, 1)}
    widths = [sides[r.kind][0] for r in records]
    heights = [sides[r.kind][1] * r.count for r in records]
    tiles = 0
    for r, w in zip(records, widths):
        if w:
            if (r.right - r.left) % w:
                return False
            tiles += (r.right - r.left) // w * r.count
    if tiles != z.n:
        return False
    states = [dict()]
    active = set()
    for x in range(z.W):
        now = {i for i, r in enumerate(records) if r.left <= x < r.right}
        stay = active & now
        born = now - stay
        orders = []
        for kind in (False, True):
            old = sorted(
                (i for i in stay if (records[i].kind == "B") == kind), key=states[0].get
            )
            new = [i for i in born if (records[i].kind == "B") == kind]
            for i in sorted(new, key=lambda j: records[j].rank):
                rank = records[i].rank
                if rank > len(old):
                    return False
                old.insert(rank, i)
            if any(old.index(i) != records[i].rank for i in new):
                return False
            orders.append(old)
        u, v = orders
        keep = tuple(i for i in stay if not widths[i] or (x - records[i].left) % widths[i])
        ok = {tuple(s[i] for i in keep) for s in states}
        states = []
        for slots in combinations(range(len(now)), len(u)):
            lu, lv = iter(u), iter(v)
            seq = [next(lu) if i in slots else next(lv) for i in range(len(now))]
            y = 0
            coords = {}
            for i in seq:
                coords[i] = y
                y += heights[i]
            if y != z.H or any(records[i].y not in (None, coords[i]) for i in now):
                continue
            if tuple(coords[i] for i in keep) in ok:
                states.append(coords)
        if not states:
            return False
        active = now
    return bool(states)


def paint(z, answer):
    cells = set()
    for x, y, u, v, m, n in answer.grids:
        expect(sorted((u, v)) == [z.a, z.b] and min(m, n) > 0 and min(x, y) >= 0)
        expect(x + u * m <= z.W and y + v * n <= z.H)
        for i in range(x, x + m * u):
            for j in range(y, y + n * v):
                expect((i, j) not in cells, z, i, j)
                cells.add((i, j))
    expect(len(cells) == z.a * z.b * z.n)
    vacant = [
        (i, j)
        for x, y, w, h in answer.vacancies
        for i in range(x, x + w)
        for j in range(y, y + h)
    ]
    expect(len(vacant) == len(set(vacant)) == z.waste)
    expect(set(vacant) == {(i, j) for i in range(z.W) for j in range(z.H)} - cells)


def small_instances(W, H, a, b, limit):
    def visit(free, tiles, holes):
        if not free:
            if tiles:
                yield Instance(W, H, a, b, len(tiles)), Layout(tiles, holes)
            return
        x, y = min(free)
        if len(holes) < limit:
            yield from visit(free - {(x, y)}, tiles, holes + ((x, y, 1, 1),))
        for w, h in ((a, b), (b, a)):
            if x + w > W or y + h > H:
                continue
            area = {(i, j) for i in range(x, x + w) for j in range(y, y + h)}
            if area <= free:
                yield from visit(free - area, tiles + (Grid(x, y, w, h, 1, 1),), holes)

    yield from visit({(x, y) for x in range(W) for y in range(H)}, (), ())


def check(z, layout, stats, mutate, rng):
    groups, transfers = extract(z, layout)
    expect(len(groups) <= 16 * (1 + len(layout.vacancies) + transfers))
    expect(transfers == 0 or z.H >= z.a * z.b)
    bits = encode(*z, groups)
    result = read(*z, bits)
    expect(result.vacancies == tuple(sorted(layout.vacancies)), z, layout)
    paint(z, result)
    stats["physical"] += 1
    stats["transfers"] += transfers
    stats["tiles"] += z.n
    stats["below"] += z.H < z.a * z.b
    if not mutate:
        return
    for step in range(7):
        rec = list(groups)
        for _ in range(step % 4):
            j = rng.randrange(len(rec))
            r = rec[j]
            if r.kind == "V" and rng.randrange(2):
                rec[j] = r._replace(y=rng.choice([None, rng.randrange(z.H - r.count + 1)]))
            else:
                at = [
                    i
                    for i, r2 in enumerate(rec)
                    if r2.left <= r.left < r2.right and (r2.kind == "B") == (r.kind == "B")
                ]
                rank = rng.randrange(len(at))
                for i in at:
                    if rec[i].left == r.left and rec[i].rank == rank:
                        rec[i] = rec[i]._replace(rank=r.rank)
                rec[j] = r._replace(rank=rank)
        expected = brute(z, rec)
        actual = verify(*z, encode(*z, rec))
        expect(expected == actual, z, rec, expected, actual)
        stats["oracle YES" if actual else "oracle NO"] += 1


def main():
    stats = Counter()
    rng = Random(55)
    for a, b, cap, limit in ((2, 3, 8, 3), (2, 5, 10, 3), (3, 4, 10, 3), (1, 2, 5, 1)):
        for W in range(1, cap + 1):
            for H in range(1, cap + 1):
                for index, (z, layout) in enumerate(small_instances(W, H, a, b, limit)):
                    check(z, layout, stats, index < 18 and len(layout.grids) <= 12, rng)
        print(a, b, dict(stats), flush=True)
    import verify_61
    from run_packets import read as packet

    z = normalize(*verify_61.member(2))
    layout = packet(*verify_61.member(2), verify_61.word())
    original = Layout(
        tuple(Grid(*layout.tile(i), 1, 1) for i in range(z.n)),
        tuple((27 * i, 28 * i - 1, 1, 1) for i in range(1, 5)),
    )
    check(z, original, stats, False, rng)
    bands, t = extract(z, original)
    raw = encode(*z, bands)
    print(
        "300 tiles",
        len(bands),
        "bands",
        len(raw),
        "bits",
        t,
        "transfers",
        len(read(*z, raw).grids),
        "grids",
    )
    print("totals", dict(stats))


if __name__ == "__main__":
    main()
