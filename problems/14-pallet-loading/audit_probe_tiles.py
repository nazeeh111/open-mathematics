"""Audit the physical reader against normalized and original coordinates."""

from collections import Counter

from audit_transport_shells import tiles
from waste_kernel import Grid, Instance, check_grids, normalize

from probe_tiles import ShellPacking, decide
from transport_copies import check


def specimen(q, g, swapped):
    w, h = 12 * q + 5, 12 * q + 3
    n = (w * h - 3) // 12
    A, B = g * w + g - 1, g * h + g // 2
    if swapped:
        A, B = B, A
    x = Instance(A, B, 4 * g, 3 * g, n)
    check(normalize(*x).waste == 3)
    check(decide(*x) and decide(*x[:4], 1) and not decide(*x[:4], n + 1))
    layout = ShellPacking(*x[:4])
    check(layout.capacity == n)
    return x, layout


def small(stats):
    for q in (2, 4, 6, 8, 12):
        x, layout = specimen(q, 1, False)
        by_cells = {}
        actual = set()
        for i in range(x.n):
            a, b, w, h = layout.tile(i)
            actual.add((a, b, w, h))
            for u in range(a, a + w):
                for v in range(b, b + h):
                    check((u, v) not in by_cells)
                    by_cells[u, v] = i
        check(actual == set(tiles(3, (1, 2) * (q // 2))))
        grids = [Grid(*t, 1, 1) for t in sorted(actual)]
        check(check_grids(x, grids))
        for u in range(x.W):
            for v in range(x.H):
                check(layout.covering(u, v) == by_cells.get((u, v)))
        check(x.W * x.H - len(by_cells) == 3)
        stats["small boards"] += 1
        stats["painted tiles"] += x.n
        stats["cell queries"] += x.W * x.H


def large(stats):
    for m in (0, 12, 64, 1024):
        q = 6 << m
        for g in (1, 17, 2**4096 + 7):
            for swapped in (False, True):
                instance, layout = specimen(q, g, swapped)
                n = instance.n
                ranks = sorted({0, 1, 2, 3, 20, n // 3, n // 2, n - 2, n - 1})
                samples = []
                for i in ranks:
                    x, y, w, h = layout.tile(i)
                    check(
                        layout.covering(x, y)
                        == layout.covering(x + w - 1, y + h - 1)
                        == i
                    )
                    samples.append(Grid(x, y, w, h, 1, 1))
                check(check_grids(Instance(*instance[:4], len(samples)), samples))
                u, v = 4 * (q + 1) * g, 6 * q * g
                for j in range(3):
                    p = u, v + j * g
                    check(layout.covering(*(p[::-1] if swapped else p)) is None)
                if g > 1:
                    check(layout.covering(instance.W - 1, instance.H - 1) is None)
                stats["five-input boards"] += 1
                stats["large tile queries"] += len(samples)
        print(
            f"m={m} | normalized walls {layout.W.bit_length()} and "
            f"{layout.H.bit_length()} bits | count {n.bit_length()} bits",
            flush=True,
        )


if __name__ == "__main__":
    stats = Counter()
    small(stats)
    large(stats)
    print(dict(stats))
    print("PASS")
