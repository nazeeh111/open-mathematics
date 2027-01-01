"""Compare the checked compiler with a separate enumeration and physical tilings.

Run from the pallet-loading directory after building the Lean library.
All indices here are integral unit-cell indices. The comparison keys
are left, right, bottom and top, numbered 0 to 3. Figure 1 is checked
for all orders, including the four excluded orders.
"""

from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from subprocess import run

from cell_solver import Cell


def require(ok, *evidence):
    if not ok:
        raise ArithmeticError(evidence)


BITS = (0, 1)
FIGURE = (
    9,
    10,
    28,
    27,
    [((1,), (1,)), ((8,), (0,)), ((1,), (1,)), ((6,), (7,))],
    [(1, 1), (8, 1), (1, 7), (8, 7)],
)


def windows():
    """Independently cut a window across four infinite rectangular grids."""
    yield FIGURE
    yield 6, 7, 18, 14, [None] * 4, [(0, 0)] * 4
    rng = Random(1125)
    for a, b in [(3, 5), (4, 5), (5, 7), (6, 7), (7, 9), (8, 11), (9, 10)]:
        for step in range(10):
            w = rng.randrange(a + b, min(4 * b, a * b))
            h = rng.randrange(a + b, min(4 * b, a * b))
            x0 = rng.randrange(1, w)
            y0 = rng.randrange(1, h)
            choice = [rng.randrange(2) for _ in range(4)]
            if not step:
                choice = [0, 1, 1, 0]

            def grid(i, j, x0=x0, y0=y0, a=a, b=b, choice=choice):
                k = int(i >= x0) + 2 * int(j >= y0)
                u, v = (a, b) if choice[k] else (b, a)
                return (x0 + (i - x0) // u * u, y0 + (j - y0) // v * v, u, v)

            corners = []
            for j, i in product((-1, h), (-1, w)):
                x, y, u, v = grid(i, j)
                corners.append((x + u if i < 0 else w - x, y + v if j < 0 else h - y))
            sides = []
            for side in range(4):
                axis = side // 2
                start = corners[(0, 1, 0, 2)[side]][1 - axis]
                stop = (h, w)[axis] - corners[(2, 3, 1, 3)[side]][1 - axis]
                lists = ([], [])
                while start < stop:
                    x, y, u, v = grid(
                        (-1, w, start, start)[side], (start, start, -1, h)[side]
                    )
                    length = (v, u)[axis]
                    lists[length == b].append((x + u, w - x, y + v, h - y)[side])
                    start += length
                require(start == stop, side, start, stop)
                sides.append(lists)
            yield a, b, w, h, sides, corners


def signed_moments(m, z):
    """Convolve the signed cells, independently of the endpoint formulas."""
    w, h = m.W, m.H
    values = [[1] * w for _ in range(h)]
    for x, y, u, v in m.collars(z):
        for i, j in product(range(x, x + u), range(y, y + v)):
            values[j][i] -= 1
    limit = max(w, h)
    count = Counter(
        i * m.a + j * m.b
        for i in range(limit // m.a + 1)
        for j in range(limit // m.b + 1)
    )

    def transform(seq):
        return [
            sum(seq[i] * (count[k - i] - count[k - i - 1]) for i in range(k + 1))
            for k in range(len(seq))
        ]

    columns = zip(*(transform(row) for row in values))
    return [transform(col) for col in columns], values, count


def axis_data(m, axis, t, probe, slots, count):
    """Create one 18-field axis. The chosen orientation bit is 1 for B."""
    line = m.lines[axis][t]
    require(not line.blank)
    keys = sorted(line.keys)
    span = (m.W, m.H)[axis]
    choices, known = [], []
    for k in BITS:
        s = 2 * axis + k
        active, options = m.selection(s, t)
        if active:
            # On a horizontal side, a short contact belongs to B.
            code = 2 + 2 * s + axis
        else:
            code = (options[0][1] ^ axis) if options else 0
        choices.append(code)
        for orientation in BITS:
            assignment = {key: int(orientation == axis) for key in active}
            depth = m.endpoint(s, t, assignment)
            distance = span - m.a - m.b - probe if k else probe
            known.append(count[distance - depth])
    addressed = [(probe % m.dims[o ^ axis], o) for o in BITS]
    threshold = []
    for o, low, high in product(BITS, repeat=3):
        order = tuple(int((low, high)[key[0] % 2] == axis) for key in keys)
        # Invalid endpoint pairs are already rejected by separate clauses.
        # The local theorem also permits arbitrary bits on such pairs.
        entry = line.lookup.get(order)
        threshold.append(int(entry is not None and addressed[o] in entry[2]))
    dummies = m.dummy(axis, t)
    data = choices + known + threshold + [int(k in dummies) for k in addressed] + slots
    require(len(data) == 18 and all(v in BITS for v in data[2:]), data)
    return tuple(data)


def read_literal(v, mask):
    if v < 2:
        return v
    return int((mask >> (v // 2 - 1) & 1) == v % 2)


def values(a, mask):
    i, j = [read_literal(t, mask) for t in a[:2]]
    flags = a[2 + i], a[4 + j]
    bits = a[6 + 2 * i + j], a[10 + 2 * i + j]
    return flags, bits


def allowed(a, opposite, flags, bits):
    if sum(bits) + sum(a[14:16]) != sum(flags):
        return False
    for t, value in enumerate(bits):
        if value and (a[14 + t] or not a[16 + t]):
            return False
        for s in BITS:
            if (
                opposite[s] >= 2
                and not opposite[2 + 2 * s + t]
                and value != s * a[16 + t]
            ):
                return False
    return True


def independent(data):
    """Compare the direct relation to the conjunction of missing pairs."""
    a, b, c = data[:18], data[18:36], data[36]
    keys = [None] + [v // 2 - 1 for v in a[:2] + b[:2] if v >= 2]

    def good(mask):
        p, x = values(a, mask)
        q, y = values(b, mask)
        return (
            allowed(a, b, p, x)
            and allowed(b, a, q, y)
            and x[0] * y[0] + x[1] * y[1] + c == p[0] + q[0]
        )

    admitted = [i for i in range(16) if good(i)]
    total = 4 * len(keys) ** 2
    left = set(range(16))
    for u, v in product(keys, repeat=2):
        test = sum({1 << t for t in (u, v) if t is not None})
        seen = {i & test for i in admitted}
        total -= len(seen)
        left = {i for i in left if i & test in seen}
    require(left == set(admitted), data, left, admitted)
    output = sum(1 << i for i in admitted)
    return output, output, total


def physical(m, z, probes, stats):
    tiles = m.placement(z)
    moments, cells, count = signed_moments(m, z)
    origins = {}
    for i, j, w, h in tiles:
        o = int(w == m.a)
        require((o, i % h, j % w) not in origins)
        origins[o, i % h, j % w] = i, j
        for x, y in product(range(i, i + w), range(j, j + h)):
            cells[y][x] -= 1
    require(all(v == 0 for row in cells for v in row))
    stats["tile placements"] += len(tiles)
    sw, sh = m.corners[0]
    for x, y in product(range(m.W), range(m.H)):
        slots, target = [], []
        for t in BITS:
            origin = origins.get((t, x % m.dims[t], y % m.dims[t ^ 1]))
            slots.append(int(origin is not None))
            target.append(
                (0, 0) if origin is None else (int(origin[0] <= x), int(origin[1] <= y))
            )
        require(sum(i * j for i, j in target) == moments[x][y], x, y)
        stats["convolution positions"] += 1
        if x + m.a + m.b > m.W or y + m.a + m.b > m.H:
            continue
        col, row = m.lines[1][x], m.lines[0][y]
        if col.blank or row.blank:
            continue
        a = axis_data(m, 1, x, y, slots, count)
        b = axis_data(m, 0, y, x, slots, count)
        c = int(bool(count[x - sw] or count[y - sh]))
        data = a + b + (c,)
        mask = sum(z[k] << k[0] for k in col.keys | row.keys)
        p, xb = values(a, mask)
        q, yb = values(b, mask)
        require(list(zip(xb, yb)) == target, (x, y), data, mask, target)
        require(p[0] + q[0] - c == moments[x][y])
        if data not in probes:
            probes[data] = independent(data)
        require(probes[data][0] >> mask & 1, (x, y), mask, data, probes[data])
        stats["physical probes"] += 1
        stats["all four choices"] += int(len(col.keys | row.keys) == 4)
        stats["dummies addressed"] += sum(a[14:16]) + sum(b[14:16])
        if m.W == 28 and m.H == 27 and (x, y) == (1, 1):
            require(probes[data][0].bit_count() == 12, probes[data])
            stats["figure probes"] += 1


def synthetic(probes, stats):
    rng = Random(414)
    for i in range(360):

        def make():
            return (
                (rng.randrange(10), rng.randrange(10))
                + tuple(rng.randrange(2) for _ in range(12))
                + (0, 0, 1, 1)
            )

        data = make() + make() + (i % 3,)
        stats["synthetic probes"] += 1
        probes[data] = independent(data)
    # Keep the table of twelve products as a direct comparison with
    # the four scalar inequalities, independently of clause construction.
    for u, v, c in product(BITS, BITS, range(3)):
        for l, r, d, t in product(BITS, repeat=4):
            x, y = d + t - u, l + r - v
            if x in BITS and y in BITS:
                scalar = (
                    c <= l + d
                    and l + u <= c + t
                    and d + v <= c + r
                    and t + r + c <= u + v + 1
                )
                require(scalar == (x * y + c == l + d))
                stats["scalar tests"] += 1


def generate():
    probes, stats = {}, Counter()
    for index, data in enumerate(windows()):
        m = Cell(*data)
        stats["windows"] += 1
        if index == 0:
            for mask in range(16):
                z = {k: (mask >> k[0]) & 1 for k in m.F.keys}
                eligible = not (z[1, 0, 0] and not z[3, 0, 0])
                require(eligible == (not m.F.bad(z)), z)
                stats["figure orders"] += 1
                if eligible:
                    physical(m, z, probes, stats)
        else:
            physical(m, m.F.solve(), probes, stats)
    require(stats["figure probes"] == 12 and stats["all four choices"] >= 12)
    stats["distinct physical probes"] = len(probes)
    synthetic(probes, stats)
    stats["empty relations"] = sum(answer[0] == 0 for answer in probes.values())
    stats["nonempty relations"] = len(probes) - stats["empty relations"]
    stats["assignment tests"] = 16 * len(probes)
    return probes, stats


def compare(command, work):
    probes, stats = generate()
    print(dict(sorted(stats.items())), flush=True)
    lines = "".join(" ".join(map(str, row)) + "\n" for row in probes)
    proc = run(
        command, cwd=work, text=True, input=lines, capture_output=True, check=False
    )
    require(proc.returncode == 0, proc.stdout[:600], proc.stderr[:600])
    outputs = proc.stdout.splitlines()
    require(len(outputs) == len(probes), len(outputs), len(probes))
    for (row, expected), reply in zip(probes.items(), outputs):
        actual = tuple(map(int, reply.split()))
        require(expected == actual, row, expected, actual)
    print(
        "Direct probe, compiled clauses and ban count agree for", len(outputs), "rows."
    )


if __name__ == "__main__":
    compare(
        ["lake", "env", "lean", "--run", "CellReplay.lean"],
        Path(__file__).resolve().parent / "lean",
    )
