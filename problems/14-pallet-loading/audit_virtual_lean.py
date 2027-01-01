"""Differential test of the numerical virtual row computation in Lean 4.

Each row is checked both against the virtual-line tables of the
four-sided solver and against a direct list of the selected tiles.
The script expects the Lean library to have been built first.
"""

from collections import Counter
from pathlib import Path
from subprocess import run

from cell_solver import Cell

from audit_cell_lean import require, windows


def frames():
    for idx, data in enumerate(windows()):
        model = Cell(*data)
        orders = [model.F.solve()]
        if idx == 0:
            orders = []
            for mask in range(16):
                z = {k: (mask >> k[0]) & 1 for k in model.F.keys}
                if not model.F.bad(z):
                    orders.append(z)
            require(len(orders) == 12)
        a, b, w, h, sides, corners = data
        rotated = Cell(
            a,
            b,
            h,
            w,
            sides[2:] + sides[:2],
            [(corners[i][1], corners[i][0]) for i in (0, 2, 1, 3)],
        )
        for order in orders:
            tiles = sorted(model.placement(order))
            yield idx == 0 and not any(order.values()), model, order, tiles
            rz = {((k + 2) % 4, i, j): v for (k, i, j), v in order.items()}
            other = sorted(rotated.placement(rz))
            require(other == sorted((y, x, v, u) for x, y, u, v in tiles))
            yield False, rotated, rz, other


def tape(model, side, z):
    axis = side // 2
    low = model.corners[(0, 1, 0, 2)[side]]
    high = model.corners[(2, 3, 1, 3)[side]]
    extents = (low[1 - axis], low[axis], high[1 - axis], high[axis])
    start = extents[0]
    contacts = []
    for _, kind, k in model.contact_order(side, z):
        depth = model.sides[side][kind][k]
        contacts.append((1 - kind, start, depth))
        start += model.dims[kind]
    wall = int(model.sides[side] is None)
    if not wall:
        require(start + extents[2] == (model.H, model.W)[axis])
    return extents + (wall, len(contacts)), contacts


def query(model, z, tiles, stats):
    header = [model.a, model.b, model.W, model.H, len(tiles)]
    for x, y, u, v in tiles:
        header.extend([x, y, int(u == model.a)])
    sides = []
    for side in range(4):
        info, contacts = tape(model, side, z)
        header.extend(info)
        for row in contacts:
            header.extend(row)
        sides.append(contacts)
        stats["contacts"] += len(contacts)
        stats["zero depths"] += sum(d == 0 for _, _, d in contacts)
        stats["walls"] += info[4]
    stats["windows with orders"] += 1
    stats["physical tiles"] += len(tiles)
    return header, sides


def expected(m, z, tiles, sides, stats, sample):
    seq = []
    w, h, a, b = m.W, m.H, m.a, m.b
    coin = Counter(a * i + b * j for i in range(h // a + 1) for j in range(h // b + 1))
    for y in range(h):
        line = m.lines[0][y]
        pieces = []
        for x, start, u, v in tiles:
            if y >= start and (y - start) % u == 0:
                pieces.append((int(u == a), x, 0))
                stats["selected beyond tile"] += int(y >= start + v)
        for top in (0, 1):
            for t, p, d in sides[2 + top]:
                extra = bool(coin[y - h + d]) if top else not coin[y - d]
                if extra:
                    pieces.append((t, p, 1))
                    stats["dummy intervals"] += 1
        left = m.endpoint(0, y, z)
        right = m.endpoint(1, y, z)
        seq.extend([y, int(line.blank), left, right, len(pieces)])
        for item in pieces:
            seq.extend(item)
        stats["rows"] += 1
        if line.blank:
            require(not pieces)
            stats["blank rows"] += 1
            continue
        lo, hi, slots = line.get(z)
        require((left, right) == (lo, hi))
        require({(p % m.dims[t], t) for t, p, d in pieces if not d} == slots)
        require({(p % m.dims[t], t) for t, p, d in pieces if d} == m.dummy(0, y))
        at = left
        ordered = sorted(pieces, key=lambda r: r[1])
        for t, p, _ in ordered:
            require(at == p, m.W, m.H, y, ordered, at)
            at += m.dims[1 - t]
        require(at == w - right, w, h, y, ordered, at)
        if sample and y in (19, 20):
            print("Figure row", y, "bounds", left, w - right, "pieces", ordered)
            if y == 19:
                require(ordered == [(1, 1, 0), (1, 10, 0), (1, 19, 0)])
            else:
                require(ordered == [(0, 1, 1), (1, 11, 0)])
    return seq


def compare(command, work):
    inputs, outputs, stats = [], [], Counter()
    for sample, model, z, tiles in frames():
        header, sides = query(model, z, tiles, stats)
        want = expected(model, z, tiles, sides, stats, sample)
        inputs.append(" ".join(map(str, header)))
        outputs.append(want)
    for k in (
        "blank rows",
        "selected beyond tile",
        "walls",
        "zero depths",
        "dummy intervals",
    ):
        require(stats[k] > 0, k)
    print(dict(sorted(stats.items())), flush=True)
    result = run(
        command,
        cwd=work,
        input="\n".join(inputs) + "\n",
        capture_output=True,
        text=True,
        check=False,
    )
    require(result.returncode == 0, result.stdout[:400], result.stderr[:500])
    rows = result.stdout.splitlines()
    require(len(rows) == len(inputs), len(rows))
    for i, (line, want) in enumerate(zip(rows, outputs)):
        row = list(map(int, line.split()))
        require(len(row) == len(want), i, len(row), len(want))
        for j, (got, val) in enumerate(zip(row, want)):
            require(got == val, i, j, got, val)
    print("Lean matches all", sum(map(len, outputs)), "numeric fields.")


if __name__ == "__main__":
    compare(
        ["lake", "env", "lean", "--run", "CellRowReplay.lean"],
        Path(__file__).resolve().parent / "lean",
    )
