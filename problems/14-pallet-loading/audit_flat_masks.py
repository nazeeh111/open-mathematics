"""Independent direct cover and lift tests of flat_masks.py."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd
from random import Random

from flat_masks import Mask, SideMap, domain, prepare, verify


def need(ok, *args):
    if not ok:
        raise ArithmeticError(args)


def box(x, y, w, h):
    return {(i, j) for i in range(x, x + w) for j in range(y, y + h)}


def paint(plan):
    out = set()
    for x, y, W, H, u, v in plan:
        cells = box(x, y, W, H)
        need(not out & cells and W % u == H % v == 0, x, y, W, H)
        out.update(cells)
    return out


def exact(F, a, b):
    pts = sorted(F)
    indices = {p: j for j, p in enumerate(pts)}
    choices = []
    for x, y in pts:
        candidates = set()
        for u, v in ((a, b), (b, a)):
            tile = box(x, y, u, v)
            if tile <= F:
                candidates.add(sum(1 << indices[p] for p in tile))
        choices.append(tuple(candidates))

    @lru_cache(None)
    def recurse(unfilled):
        if not unfilled:
            return True
        first = (unfilled & -unfilled).bit_length() - 1
        return any(
            used & unfilled == used and recurse(unfilled ^ used)
            for used in choices[first]
        )

    return recurse((1 << len(pts)) - 1)


def mask(F):
    cols = []
    X = sorted({x for x, y in F})
    left = X[0] - 1
    lines = []
    for i in X:
        if i != left + 1:
            raise ValueError("gap")
        left = i
        c = []
        for j in sorted(y for x, y in F if x == i):
            if c and c[-1][1] == j:
                c[-1] = (c[-1][0], j + 1)
            else:
                c.append((j, j + 1))
        if cols and tuple(c) == cols[-1]:
            continue
        lines.append(i)
        cols.append(tuple(c))
    return Mask(tuple(lines + [X[-1] + 1]), tuple(cols))


def audit(F, a, b, counts):
    case = mask(F)
    hole = domain(case, a, b)
    gold = exact(F, a, b)
    reduction = prepare(case, a, b)
    if reduction is not None:
        counts["multiple pieces"] += len(reduction.pieces) > 1
        counts["side changed"] += any(p.change.B < p.b for p in reduction.pieces)
    output = None if reduction is None else reduction.solve()
    need((output is not None) == gold, case, a, b, output, gold)
    if gold:
        need(verify(case, a, b, output) and paint(output) == F, case, output)
        counts["positive"] += 1
        counts["returned grids"] += len(output)
    else:
        counts["negative"] += 1
    counts["annuli" if hole else "disks"] += 1
    counts["gcd cases"] += gcd(a, b) > 1
    counts["bars"] += min(a, b) == 1


def small(counts):
    for bits in range(1, 512):
        F = {
            (i - 1, j - 1)
            for i, j in product(range(3), repeat=2)
            if bits >> (3 * i + j) & 1
        }
        for a, b in ((1, 2), (2, 1), (1, 3), (2, 3), (2, 2)):
            try:
                domain(mask(F), a, b)
            except ValueError:
                continue
            audit(F, a, b, counts)
    for a, b in ((1, 2), (1, 3), (2, 3), (3, 2), (2, 5), (3, 4), (4, 6)):
        for k in (1, 2, 3, 4, 5):
            W = k * b
            F = box(-7, -5, W, a * 3) | box(-7 + b, -5 + a * 3, W, 2 * a)
            if k > 1:
                audit(F, a, b, counts)
                audit(F - {(-7, -5)}, a, b, counts)
            for i, j in ((k, k), (k + 1, k), (k, k + 1)):
                w, h = b, a
                R = box(i, j, w, h)
                region = box(0, 0, 2 * i + w, 2 * j + h) - R
                audit(region, a, b, counts)
                if i > 1 and j > 1:
                    audit(region - {(0, 0)}, a, b, counts)
        for s in range(2):
            F = box(0, 0, 2 * a, 2 * b) | box(2 * a, s, 2 * b, 2 * a)
            audit(F, a, b, counts)
            audit(F - {(0, 0)}, a, b, counts)


def residues(counts):
    rng = Random(1426)
    for a in range(1, 10):
        for b in range(a + 1, 4 * a + 12):
            if gcd(a, b) != 1:
                continue
            z = sorted({rng.randrange(1, 5 * a * b + 1) for _ in range(8)} | {0})
            cc = SideMap(Mask(tuple(z), tuple(((0, z[-1]),) for _ in z[1:])), a, b)
            I = {x * pow(a, -1, b) % b for x in z}
            F = sorted(
                {
                    a * i + j * b + n * a * b
                    for i in I
                    for j in range(a)
                    for n in (-1, 0, 1)
                }
            )
            B = cc.B
            need(a < B <= a * (len(z) + 1) and B <= b and gcd(a, B) == 1)
            last = None
            for x in F:
                y = cc.forward(x)
                need((last is None or y > last) and (x - y) % a == 0, x, y)
                need(x // b == y // B and cc.back(y) == x)
                last = y
                counts["retained levels"] += 1
            for z in range(2 * a * B):
                x = cc.back(z)
                y = cc.back(z + a)
                u = cc.back(z + B)
                need((y - x) >= 0 and (y - x) % a == 0 and u == x + b)
                counts["index step pairs"] += 1


def examples():
    b = (1 << 4096) + 1
    a = 2
    D = Mask((0, 2 * b, 4 * b), (((0, 8),), ((0, 4),)))
    large = prepare(D, a, b)
    (p,) = large.pieces
    grids = large.solve(100)
    need(len(grids) == 6 and verify(D, a, b, grids))
    print(
        "4097-bit side",
        p.change.B,
        "kernel cells",
        p.mask.area,
        "output grids",
        len(grids),
    )

    P = a * b
    Q = (1 << 4097) + 17
    d = P * Q
    G = Mask((0, d, 2 * d), (((0, 2 * d),), ((0, d),)))
    r = prepare(G, a, b)
    (piece,) = r.pieces
    B = piece.change.B
    w = piece.mask.xs[1]
    need(piece.mask == Mask((0, w, 2 * w), (((0, 2 * w),), ((0, w),))))
    small = ((0, 0, w, 2 * w, a, B), (w, 0, w, w, B, a))
    layout = r.lift((small,))
    need(verify(G, a, b, layout) and len(layout) == 2)
    tiles = sum((W // u) * (H // v) for x, y, W, H, u, v in layout)
    need(tiles == G.area // P)
    print(
        "notched disk",
        G.xs[-1].bit_length(),
        "wall bits",
        tiles.bit_length(),
        "count bits",
        len(layout),
        "grids",
        w // (a * B),
        "retained periods",
    )
    try:
        r.lift((small[:1],))
    except ValueError:
        pass
    else:
        raise ArithmeticError("accepted missing grid")
    try:
        r.solve(100)
    except OverflowError:
        pass
    else:
        raise ArithmeticError("missed explicit area guard")

    g = (1 << 4200) + 11
    half = box(0, 0, 4, 6) | box(4, 1, 6, 4)
    sample = mask(half)
    scaled = Mask(
        tuple(g * x for x in sample.xs),
        tuple(tuple((g * y, g * t) for y, t in c) for c in sample.columns),
    )
    r = prepare(scaled, 4 * g, 6 * g)
    result = r.solve(100)
    need(len(r.pieces) == 2 and verify(scaled, 4 * g, 6 * g, result))
    print(
        "translation classes",
        len(r.pieces),
        "gcd bits",
        g.bit_length() + 1,
        "output grids",
        len(result),
    )

    hole = Mask(
        (0, b, 3 * b, 4 * b),
        (((0, 6 * b),), ((0, 2 * b), (4 * b, 6 * b)), ((0, 6 * b),)),
    )
    plan = prepare(hole, a, b)
    r = plan.solve(256)
    need(r is not None and verify(hole, a, b, r))
    print(
        "annulus",
        sum(p.mask.area for p in plan.pieces),
        "kernel cells",
        len(r),
        "grids",
        (hole.area // P).bit_length(),
        "count bits",
    )


if __name__ == "__main__":
    counts = Counter()
    small(counts)
    residues(counts)
    print("PASS", dict(counts), flush=True)
    examples()
