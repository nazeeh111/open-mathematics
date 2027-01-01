"""Replay marked column and row records using the independent Lean definitions.

The byte parser below extracts the rank, insertion and orientation fields.
It checks them against the actual positions in the given source. The Lean
driver receives integer lists, never the Python functions or their bytecode.
"""

import subprocess
from bisect import bisect_left
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random

import marked_example as example
import marked_lines as ml
from replay_marked import family, hole_filling, occupation, periods

if not __debug__:
    raise RuntimeError("Run the audit with assertions enabled")


def vector(seq):
    return [len(seq), *seq]


def pairs(items):
    return [len(items), *(n for pair in items for n in pair)]


def flatten(rectangles):
    return [n for r in rectangles for n in r]


def rightmost(source, w):
    """Independent normal form. Always delete the last available block."""
    u = list(source)
    while True:
        for i in range(len(u) - w, -1, -1):
            if u[i : i + w] == [u[i]] * w:
                del u[i : i + w]
                break
        else:
            return u


class Cases:
    def __init__(self):
        self.rows = []
        self.expected = []
        self.counts = Counter()

    def add(self, args, expected, group):
        self.rows.append(" ".join(map(str, args)))
        self.expected.append(expected)
        self.counts[group] += 1

    def words(self):
        for w in range(1, 6):
            for m in range(7):
                for u in product(range(min(w, 3)), repeat=m):
                    z, hist = ml.reduce_phases(list(u), w)
                    assert z == rightmost(u, w)
                    self.add(
                        [0, w, *u],
                        vector(z) + pairs(hist) + [1] + vector(u),
                        "reductions",
                    )
        for m in (2, 3, 4, 5, 11):
            for d in range(1, 20):
                u = [k % m for k in range(d)]
                s = u + [x for k in reversed(u) for x in [k] * (m - 1)]
                z, hist = ml.reduce_phases(s, m)
                assert not z and len(hist) == d
                self.add([4, m, *vector(z), *pairs(hist)], [1] + vector(s), "nested")
                for bad in ([(1, 0)], [(0, m)], hist + [(len(s) + 1, 0)]):
                    self.add(
                        [4, m, *vector(z), *pairs(bad)], [0], "invalid restorations"
                    )

    def transition(self, h, w, t, support, before, new, after):
        # Tokens are a vacancy, another orientation, or two plus a phase.
        def parse(lo, pieces):
            coords, raw, absent = [], [], []
            for token in pieces:
                if not token:
                    absent.append(lo)
                    lo += 1
                elif token == 1:
                    lo += w
                else:
                    coords.append(lo)
                    raw.append(token - 2)
                    lo += h
            return coords, raw, absent

        starts, old, prev = parse(support, before)
        newstarts, target, curr = parse(new, after)
        kept = [(y, c) for y, c in zip(starts, old) if c != t % w]
        fresh = [(y, c) for y, c in zip(newstarts, target) if c != t % w]
        assert kept == fresh

        def ranks(xs):
            return vector([bisect_left(starts, y) for y in xs])

        self.add(
            [1, h, w, t, support, new, *vector(before), *after],
            ranks(prev) + ranks(curr) + vector(rightmost(target, w)) + [1],
            "transitions",
        )
        self.counts["internal new vacancies"] += sum(
            y < i < y + h for i in curr for y in starts
        )
        self.counts["empty intervals"] += int(not before or not after)

    def cuts(self):
        rng = Random(3107)
        for h, w in ((2, 3), (3, 2), (4, 7), (7, 4), (5, 11), (11, 5)):
            for i in range(300):
                t = rng.randrange(1, 7 * h * w)

                def gap(n, h=h, w=w, t=t):
                    out = []
                    while n:
                        k = rng.choice([v for v in (1, h, w) if v <= n])
                        out.append(0 if k == 1 else 1 if k == w else 2 + t % w)
                        n -= k
                    return out

                L, R = rng.randrange(h * w), rng.randrange(h * w)
                p = rng.randrange(w)
                if i % 3 == 0:
                    before = gap(rng.randrange(3 * w))
                    after = gap(rng.randrange(3 * w))
                    if i % 15 == 0:
                        before = []
                else:
                    root = max(L, R) + rng.randrange(h + w)
                    before, after = gap(root - L), gap(root - R)
                    for _ in range(1 + i % 4):
                        before.append(2 + p)
                        after.append(2 + p)
                        q = rng.randrange(h + w)
                        before.extend(gap(q))
                        after.extend(gap(q))
                        p = rng.randrange(w)
                    before.extend(gap(rng.randrange(2 * w)))
                    after.extend(gap(rng.randrange(2 * w)))
                self.transition(h, w, t, L, before, R, after)

    def sweeps(self, a, b, extent, lines, marks, bits=None, board=None):
        """Each line supplies its support interval and all original incident tiles."""
        n = len(lines)
        if not n:
            return
        data, locations = [], []
        old_lo = old_hi = 0
        old_miss = []
        old_starts = [[], []]
        words = [[], []]
        nr = [0, 0]
        np = [0, 0]
        events = orient = exposed = 0

        def read(value):
            if bits is not None:
                assert bits.number() == value
            return value

        for t, (low, high, miss, incident) in enumerate(lines):
            mark = t in marks
            trigger = t + 1 < n and bool(miss or lines[t + 1][2])
            keep = mark or trigger
            events += int(keep)
            self.counts["unmarked restorations"] += int(trigger and not mark)
            self.counts["two moving ends"] += int(
                t and old_lo != low and old_hi != high
            )
            data.extend([low, high, int(mark), *vector(miss)])
            mix = [int(h == b) for x, y, w, h in incident] if mark else []
            data.extend(vector(mix))
            by_type, ranks, normal = [], [], []
            dirty = bool(old_miss or miss)
            for j, (h, w) in enumerate(((a, b), (b, a))):
                observed = [(x, y) for x, y, u, v in incident if v == h and u == w]
                by_type.append(observed)
                raw = [x % w for x, y in observed]
                base = old_starts[j]
                old_r = [read(bisect_left(base, y)) for y in old_miss]
                new_r = [read(bisect_left(base, y)) for y in miss]
                nr[j] += len(old_r) + len(new_r)
                ranks.append(vector(old_r) + vector(new_r))
                old_starts[j] = [y for x, y in observed]
                z, hist = ml.reduce_phases(raw, w)
                assert z == rightmost(raw, w)
                source = words[j] if dirty else rightmost(words[j], w)
                check = ml.Bits(max(high, old_hi, w).bit_length())
                assert (
                    ml.advance(
                        check,
                        t % w,
                        w,
                        h,
                        source,
                        (old_lo, old_hi),
                        (low, high),
                        old_miss,
                        miss,
                        base,
                    )
                    == z
                )
                normal.append(hist if keep else [])
                words[j] = raw
            q = extent // (a * b)
            assert sum(map(len, normal)) <= q
            for j, hist in enumerate(normal):
                np[j] += len(hist)
                if keep and q:
                    read(len(hist))
                    for rank, phase in hist:
                        read(rank)
                        read(phase)
                data.extend(ranks[j] + pairs(hist))
            if mark:
                locations.extend([t, *pairs(by_type[0]), *pairs(by_type[1])])
                exposed += 1
                orient += len(mix)
                if bits is not None:
                    for z in mix:
                        assert bits.bit() == z
            old_lo, old_hi, old_miss = low, high, miss

        k = sum(len(row[2]) for row in lines)
        assert max(nr) <= 2 * k and events <= exposed + 2 * k
        fields = sum(nr) + 2 * sum(np) + (2 * events if q else 0)
        assert fields <= 4 * k + (2 * (exposed + 2 * k) * (1 + q) if q else 0)
        assert orient <= exposed * (extent // a)
        expected = [1, *nr, *np, events, events, fields, orient, exposed, *locations]
        self.add([3, a, b, extent, n, *data], expected, "record sweeps")
        self.counts["line visits"] += n
        self.counts["rank fields"] += sum(nr)
        self.counts["history pairs"] += sum(np)
        self.counts["orientation bits"] += orient
        if board is not None:
            self.add(
                [
                    2,
                    a,
                    b,
                    n,
                    extent,
                    len(board),
                    *(int(t in marks) for t in range(n)),
                    *flatten(board),
                ],
                expected,
                "direct geometry",
            )

    def packing(self, source, grids):
        plan = ml.wk.reduce_pallet(*source)
        assert plan.answer is None and ml.wk.check_grids(plan.core, grids)
        S = ml.Scheme.make(plan.core)
        cells = occupation(plan.core, grids)
        if S.flip:
            cells = {(y, x): (v, u, h, w) for (x, y), (u, v, w, h) in cells.items()}
        W, H, a, b = S.W, S.H, S.a, S.b
        board = sorted(set(cells.values()))
        raw = ml.encode(*source, grids)
        result = ml.decode(*source, raw)
        assert result and ml.wk.check_grids(plan.original, plan.lift(result))
        bits = ml.Bits(S.d, raw)
        holes = sorted(set(product(range(W), range(H))) - cells.keys())
        assert [(bits.number(), bits.number()) for _ in range(S.k)] == holes
        marked = set(range(S.p - 1, W, S.p)) if S.bands else {x for x, y in holes}

        def line(t):
            tiles = sorted(
                {v for (x, y), v in cells.items() if x == t}, key=lambda v: v[1]
            )
            return 0, H, [y for x, y in holes if x == t], tiles

        table = [line(t) for t in range(W)]
        self.sweeps(a, b, H, table, marked, board=board)
        if marked:
            self.sweeps(a, b, H, table[: max(marked) + 1], marked, bits=bits)
        if S.bands:
            groups = sorted({x // S.p for x, y in holes if x not in marked})
            for group in groups:
                lo, hi = group * S.p, min(W, group * S.p + S.p - 1)
                rows = {y for x, y in holes if lo <= x < hi}
                clamped = []
                for t in range(max(rows) + 1):
                    left, right = cells.get((lo - 1, t)), cells.get((hi, t))
                    first = left[0] + left[2] if left else lo
                    last = right[0] if right else hi
                    tiles = sorted(
                        {
                            (v[1], v[0], v[3], v[2])
                            for (x, y), v in cells.items()
                            if y == t and first <= x < last
                        },
                        key=lambda v: v[1],
                    )
                    miss = [x for x, y in holes if y == t and first <= x < last]
                    clamped.append((first, last, miss, tiles))
                self.sweeps(a, b, S.p - 1, clamped, rows, bits=bits)
                self.counts["stripe sweeps"] += 1
        bits.finish(S.cap)
        self.counts["data bits read"] += bits.i
        self.counts["physical packings"] += 1
        self.counts["transposed packings"] += int(S.flip)
        return raw

    def physical(self):
        T, _ = example.board()
        assert self.packing(example.X, T).hex() == "4082008200084200802008401080100800"
        for kind in (family, periods):
            short = self.packing(*kind(100))
            assert self.packing(*kind(2**1200)) == short
        for a, b in ((2, 3), (2, 5), (3, 4), (3, 5), (4, 5)):
            for W, H in product(range(b, 14), range(b, 12)):
                n, k = divmod(W * H, a * b)
                if not k or k > 9 or n > 19:
                    continue
                X = W, H, a, b, n
                plan = ml.wk.reduce_pallet(*X)
                if plan.answer is not None or tuple(plan.core) != X:
                    continue
                grids = hole_filling(*X, seed=W + H)
                if grids:
                    self.packing(X, grids)


def main(command=None, cwd=None):
    cases = Cases()
    cases.words()
    cases.cuts()
    cases.physical()
    print(dict(sorted(cases.counts.items())), flush=True)
    if command is None:
        command = ["lake", "env", "lean", "--run", "MarkedReplay.lean"]
        cwd = Path(__file__).resolve().parent / "lean"
    proc = subprocess.run(
        command,
        cwd=cwd,
        text=True,
        input="\n".join(cases.rows) + "\n",
        capture_output=True,
        check=False,
    )
    if proc.returncode:
        raise RuntimeError((proc.returncode, proc.stderr[-1000:], proc.stdout[-1000:]))
    replies = proc.stdout.splitlines()
    assert len(cases.rows) == len(replies), (len(cases.rows), len(replies), proc.stderr)
    for i, (row, expected, answer) in enumerate(
        zip(cases.rows, cases.expected, replies)
    ):
        got = list(map(int, answer.split()))
        assert got == expected, (i, row[:1000], expected[:250], got[:250])
    print("Lean and Python agree on", len(replies), "rows.")


if __name__ == "__main__":
    main()
