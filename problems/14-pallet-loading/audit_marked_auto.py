"""Physical replay of the automatic bit reader on the Lean search branch.

Read the actual kernel dimensions first. Build a fresh marked-column bit
stream, supply a completion from the independent explicit tiler and
compare with the source geometry. No completion tiles travel in the
marked-line word.
"""

import subprocess
from collections import Counter
from itertools import product
from pathlib import Path

import marked_lines as ml
from audit_marked_lean import Cases, flatten, pairs, vector
from replay_marked import occupation

from audit_marked_bits import binary, serialize, unpack

if not __debug__:
    raise RuntimeError("Run the audit with assertions enabled")


def run(command, cwd, lines):
    query = "".join(" ".join(map(str, x)) + "\n" for x in lines)
    result = subprocess.run(
        command, cwd=cwd, text=True, input=query, capture_output=True, check=False
    )
    if result.returncode:
        raise RuntimeError(
            (result.returncode, result.stderr[-1000:], result.stdout[-1000:])
        )
    rows = result.stdout.splitlines()
    assert len(rows) == len(lines), (len(rows), len(lines), result.stderr)
    return [list(map(int, s.split())) for s in rows]


class Catalog(Cases):
    def __init__(self):
        super().__init__()
        self.inventory = []

    def packing(self, source, grids):
        self.inventory.append((source, grids))
        return ml.encode(*source, grids)

    def scaled(self):
        for source, grids in self.inventory[:6]:
            W, H, a, b, n = source
            g = 2**600 + 5
            X = g * W + g - 1, g * H + g // 2, b * g, a * g, n
            self.inventory.append((X, grids))


def simulate(source, old, grids, board, K, d, stats):
    """Skip incomparable kernel choices explicitly."""
    W, H, a, b, n = board
    if H >= 3 * a * b:
        stats["outside short hypothesis"] += 1
        return None
    if old == board:
        tiles = grids
    elif (old.H, old.W, old.a, old.b, old.n) == board:
        tiles = [(y, x, h, w, r, c) for x, y, w, h, c, r in grids]
        stats["transpositions"] += 1
    else:
        stats["different geometric kernels"] += 1
        return None
    cells = occupation(board, tiles)
    boxes = sorted(set(cells.values()))
    gaps = sorted(set(product(range(W), range(H))) - cells.keys())
    assert W * H == n * a * b + K and K == len(gaps)
    assert d == 21 + 4 * K.bit_length()
    ids = {x for x, y in gaps}
    lines = []
    seen = set()
    for t in range(W):
        rects = sorted({r for (x, y), r in cells.items() if x == t}, key=lambda r: r[1])
        lines.append((0, H, [y for x, y in gaps if x == t], rects))
        if t in ids:
            seen.update(rects)

    typed = Cases()
    typed.sweeps(a, b, H, lines, ids)
    _, _, _, trace = unpack(list(map(int, typed.rows[0].split())))
    _, payload = serialize(d, H // (a * b), trace)
    code = [bit for hole in gaps for m in hole for bit in binary(m, d)] + payload
    assert 2 * K * d <= len(code) <= 618 * K * K

    removed = set(gaps)
    for rect in seen:
        removed.update(ml.cells(rect))
    # Every removed cell can travel horizontally to a completely removed column.
    for x, y in removed:
        assert any(
            all((i, y) in removed for i in range(min(x, t), max(x, t) + 1))
            and all((t, i) in removed for i in range(H))
            for t in ids
        )
    free = set(product(range(W), range(H))) - removed
    completion = ml.stair_reader.tile(free, a, b)
    assert completion is not None
    final = sorted(seen) + completion
    result = occupation(board, [(*rect, 1, 1) for rect in final])
    assert cells.keys() == result.keys()
    assert all(result[p] == r for r in seen for p in ml.cells(r))
    stats["changed completions"] += int(set(final) != set(boxes))
    stats["cases"] += 1
    stats["vacancies"] += K
    stats["reserved"] += len(seen)
    stats["retiled"] += len(completion)
    stats["source bits"] += len(code)
    stats["inputs wider than 512 bits"] += int(max(source).bit_length() > 512)
    args = [1, *source, *flatten(boxes), *flatten(final), *code]
    # Replay exact code, surplus bit, empty data, one missing tile, all tiles twice.
    gates = [1, 0, 0, 0, 0]
    expected = [2, *vector(code), *gates, 1, *pairs(gaps), *typed.expected[0][9:]]
    return args, expected


def main(command=None, cwd=None):
    if command is None:
        command = ["lake", "env", "lean", "--run", "MarkedAutoReplay.lean"]
        cwd = Path(__file__).resolve().parent / "lean"
    samples = Catalog()
    samples.physical()
    samples.scaled()
    rows = run(command, cwd, [[0, *x] for x, _ in samples.inventory])
    stats = Counter()
    trials = []
    for (source, grids), row in zip(samples.inventory, rows):
        if row[0] != 2:
            assert row[0] == 1
            stats["arithmetic affirmatives"] += 1
            continue
        _, K, d, *z = row
        old = ml.wk.reduce_pallet(*source).core
        trial = simulate(source, old, grids, tuple(z), K, d, stats)
        if trial is not None:
            trials.append(trial)
    print(dict(sorted(stats.items())), flush=True)
    assert stats["cases"] >= 100 and stats["inputs wider than 512 bits"] > 0
    responses = run(command, cwd, [args for args, _ in trials])
    for k, ((args, y), computed) in enumerate(zip(trials, responses)):
        assert y == computed, (
            k,
            args[:24],
            len(y),
            len(computed),
            y[:64],
            computed[:64],
        )
    print(
        "All",
        len(trials),
        "automatic sweeps and",
        5 * len(trials),
        "gate checks passed.",
    )


if __name__ == "__main__":
    main()
