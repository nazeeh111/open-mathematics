"""Directional unused-edge capacities for a cut with inherited perfect matchings."""

from functools import cache
from itertools import combinations, product
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
PAIRS = tuple(combinations(range(4), 2))


@cache
def capacities():
    histories = runpy.run_path(str(HERE / "paired-resources.py"))["local_histories"]()
    cells = {}
    for first, a in histories:
        for other, b in histories:
            second = ((other & 0x5555) << 1) | ((other & 0xAAAA) >> 1)
            if first & second:
                continue
            used = first | second
            capacity = (4 - (used & 255).bit_count(), 4 - (used >> 8).bit_count())
            cells.setdefault((a, b), set()).add(capacity)
    return {
        key: tuple(
            c
            for c in sorted(choices)
            if not any(c != d and c[0] <= d[0] and c[1] <= d[1] for d in choices)
        )
        for key, choices in cells.items()
    }


@cache
def available(f, left, right):
    if not f:
        return True
    cells = capacities()
    options = tuple(cells.get(pair, ()) for pair in zip(left, right))
    if not all(options):
        return False
    return transport(f, options)


@cache
def transport(f, options):
    demand = 2 * f
    for ordered in product(*options):
        cap = [[0] * 4 for _ in range(4)]
        for (i, j), (a, b) in zip(PAIRS, ordered):
            cap[i][j] = a
            cap[j][i] = b
        rows = [0] * 4
        for mask in range(1, 16):
            for j in range(4):
                rows[j] = sum(cap[i][j] for i in range(4) if mask >> i & 1)
            if sum(min(demand, x) for x in rows) < demand * mask.bit_count():
                break
        else:
            return True
    return False


if __name__ == "__main__":
    m = runpy.run_path(str(HERE / "missing-factor.py"))
    s = m["sparse"]
    costs = {}
    for n, v, *_ in s["cases"]():
        for u in s["orbit"](v):
            costs[u] = min(n, costs.get(u, 100))
    for f in range(1, 7):
        old = new = 0
        example = None
        for a, x in costs.items():
            for b, y in costs.items():
                if x + y > 48 - 8 * f or m["missing_room"](a, b) < 4 * f:
                    continue
                old += 1
                if available(f, a, b):
                    new += 1
                elif example is None:
                    example = (a, b)
        print(f, old, new, example, flush=True)
