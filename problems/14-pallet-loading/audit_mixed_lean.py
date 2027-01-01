"""Check the mixed table reader on arbitrarily interleaved boundary data.

From a genuine completion remove some interior tiles to create a common
vacancy mask. Send only this mask, the dimensions and a reordering of
the four contact tapes to Lean. A second calculation uses the cyclic
inverse of cell_solver.py on an explicitly signed array.
"""

from __future__ import annotations

from collections import Counter
from itertools import product
from pathlib import Path
from subprocess import run
from types import SimpleNamespace

from audit_cell_lean import require, windows
from audit_virtual_lean import frames, tape
from cell_solver import Cell, inv_cycle
from check_cell import direct


def pixels(tile):
    p, q, u, v = tile
    return product(range(p, p + u), range(q, q + v))


def check_inverse(cells, m, n):
    order = [[0] * n for _ in range(m)]
    for (x, y), weight in cells.items():
        order[x % m][y % n] += weight
    stage = [inv_cycle(v, m) for v in order]
    final = [inv_cycle(list(v), n) for v in zip(*stage)]
    return [final[j][i] for i in range(m) for j in range(n)]


def output(model, signs, kept, stats):
    values = []
    for m, n in ((model.a, model.b), (model.b, model.a)):
        slots = Counter((p % m, q % n) for p, q, u, v in kept if (u, v) == (n, m))
        size = len(kept) - sum(slots.values())
        expected = [slots[i, j] for i in range(m) for j in range(n)]
        calc = check_inverse(signs, m, n)
        require(calc == [m * n * v + size for v in expected], (m, n), calc, expected)
        require(all(c % (m * n) == size for c in calc))
        values.extend(expected)
        stats["slots checked"] += m * n
        stats["repeated slots"] += sum(x > 1 for x in expected)
        stats["largest multiplicity"] = max(
            stats["largest multiplicity"], max(expected)
        )
        stats["nonempty slots"] += sum(x > 0 for x in expected)
        stats["positive offsets"] += int(size > 0)
    return values


def serialize(model, order, vacant):
    bits = [model.a, model.b, model.W, model.H]
    for side in range(4):
        header, contacts = tape(model, side, order)
        bits.extend(header)
        for row in contacts:
            bits.extend(row)
    bits.extend(int((i, j) in vacant) for j in range(model.H) for i in range(model.W))
    return tuple(bits)


def repeats(stats):
    # With a prescribed mask two interior tiles can have identical slots.
    for a, b in ((2, 3), (3, 4), (4, 5), (4, 7), (5, 6)):
        for turn in (False, True):
            w, h = (b, a) if not turn else (a, b)
            stride = ((h + w - 1) // w) * w
            # If a pitch of w overlaps, use the next multiple of w.
            count = 1 + (a * b - 1 - h) // stride
            if count < 2:
                continue
            W, H = w, h + (count - 1) * stride
            tiles = [(0, i * stride, w, h) for i in range(count)]
            signed = Counter()
            for tile in tiles:
                signed.update(pixels(tile))
            require(max(signed.values()) == 1)
            gap = {(i, j) for i in range(W) for j in range(H) if not signed[i, j]}
            header = [a, b, W, H] + [0, 0, 0, 0, 1, 0] * 4
            header.extend(int((i, j) in gap) for j in range(H) for i in range(W))
            stats["records"] += 1
            stats["masked"] += 1
            stats["vacant cells"] += len(gap)
            yield tuple(header), output(SimpleNamespace(a=a, b=b), signed, tiles, stats)


def examples(stats):
    yield from repeats(stats)
    seen = set()
    opening = False
    for index, (_, model, order, tiles) in enumerate(frames()):
        if index < 24:
            if opening:
                continue
            opening = True
            # All candidate orders of the first example, valid or invalid.
            orders = [{k: mask >> k[0] & 1 for k in model.F.keys} for mask in range(16)]
        elif index < 26 or index % 5 == 0:
            orders = [order, {k: 0 for k in order}, {k: 1 for k in order}]
        else:
            continue
        # A fully empty interior and a partially punctured one as well.
        masks = [[], tiles[::2]]
        if index == 24:
            masks.append(tiles)
        for remove in masks:
            vacant = set().union(*(set(pixels(t)) for t in remove))
            kept = [t for t in tiles if t not in remove]
            for alternate in orders:
                sent = serialize(model, alternate, vacant)
                if sent in seen:
                    continue
                seen.add(sent)
                stats["records"] += 1
                stats["reordered"] += int(order != alternate)
                stats["orders failing the ordinary completion"] += int(
                    model.F.bad(alternate)
                )
                stats["masked"] += int(bool(vacant))
                stats["vacant cells"] += len(vacant)
                stats["zero interior tiles"] += int(not kept)
                counts = Counter(
                    {(i, j): 1 for i in range(model.W) for j in range(model.H)}
                )
                counts.subtract(vacant)
                for t in model.collars(alternate):
                    counts.subtract(pixels(t))
                stats["negative cells"] += sum(c < 0 for c in counts.values())
                require(sum(counts.values()) == len(kept) * model.a * model.b)
                yield sent, output(model, counts, kept, stats)


def check_orders():
    """Compare all successful orders with direct exact cover."""
    stats = Counter()
    for data in windows():
        model = Cell(*data)
        tried = []
        filled = direct(*data, all_orders=tried)
        require(filled and tried)
        stats["windows"] += 1
        stats["orders"] += len(tried)
        stats["positive"] += len(filled)
        for z in tried:
            tag = tuple(sorted(z.items()))
            require((tag in filled) == (not model.F.bad(z)))
            if tag in filled:
                require(set(model.placement(z)) == filled[tag])
        positions = {}
        baseline = None
        for assignment, tiles in filled.items():
            z = dict(assignment)
            actual = {(u, v, x % v, y % u): (x, y) for x, y, u, v in tiles}
            require(len(tiles) == len(actual))
            if baseline is None:
                baseline = actual
            else:
                require(baseline.keys() == actual.keys())
                stats["same-slot movements"] += sum(
                    actual[k] != baseline[k] for k in actual
                )
            for axis, span in enumerate((model.H, model.W)):
                for y in range(span):
                    probes = []
                    # The single comparison on each side is identified by
                    # the unique representation of the distance.
                    for side in (2 * axis, 2 * axis + 1):
                        contacts = model.sides[side]
                        if contacts is None:
                            continue
                        target = y - model.end[side][0]
                        pairs = [
                            (side, i, j)
                            for i, j in product(
                                range(len(contacts[0])), range(len(contacts[1]))
                            )
                            if model.a * i + model.b * j == target
                        ]
                        require(len(pairs) <= 1)
                        probes.extend(pairs)
                    active = tuple(
                        sorted(
                            k
                            for k, (x, t) in actual.items()
                            if y >= (x if axis else t)
                            and (y - (x if axis else t)) % k[1 if axis else 0] == 0
                        )
                    )
                    key = axis, y, tuple(z[k] for k in probes)
                    if key in positions:
                        require(
                            positions[key] == active, data, key, active, positions[key]
                        )
                        stats["reused tests"] += 1
                    else:
                        positions[key] = active
                    stats["threshold vectors"] += 1
                    stats["two comparisons"] += int(len(probes) == 2)
    for field in (
        "same-slot movements",
        "threshold vectors",
        "two comparisons",
        "reused tests",
    ):
        require(stats[field] > 0, field)
    print(dict(sorted(stats.items())), flush=True)


def compare(command, work):
    check_orders()
    stats = Counter()
    rows = list(examples(stats))
    print(dict(sorted(stats.items())), flush=True)
    for name in (
        "records",
        "masked",
        "reordered",
        "orders failing the ordinary completion",
        "negative cells",
        "nonempty slots",
        "zero interior tiles",
        "positive offsets",
        "repeated slots",
    ):
        require(stats[name] > 0, name)
    data = "".join(" ".join(map(str, t)) + "\n" for t, _ in rows)
    result = run(
        command, cwd=work, input=data, text=True, check=False, capture_output=True
    )
    require(result.returncode == 0, result.stdout[:500], result.stderr[:600])
    lines = result.stdout.splitlines()
    require(len(rows) == len(lines), len(rows), len(lines))
    for j, ((_, expected), line) in enumerate(zip(rows, lines)):
        got = list(map(int, line.split()))
        require(got == expected, j, got, expected)
    print(
        "Lean read every mixed slot count correctly from the reordered sides and mask."
    )


if __name__ == "__main__":
    compare(
        ["lake", "env", "lean", "--run", "CellTableReplay.lean"],
        Path(__file__).resolve().parent / "lean",
    )
