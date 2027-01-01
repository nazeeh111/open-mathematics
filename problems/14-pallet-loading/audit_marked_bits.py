"""Replay the marked-line bit stream using Lean and the public byte encoder."""

import subprocess
from collections import Counter
from pathlib import Path
from random import Random

import marked_lines as ml
from audit_marked_lean import Cases, flatten, vector

if not __debug__:
    raise RuntimeError("Run the audit with assertions enabled")


def binary(x, d):
    assert 0 <= x < 1 << d
    return list(map(int, f"{x:0{d}b}"))


def published(raw):
    return [bit for byte in raw for bit in binary(byte, 8)]


def unpack(u):
    """Extract the geometric view and field order from the typed replay."""
    it = iter(u)
    mode, a, b, H, n = (next(it) for _ in range(5))
    assert mode == 3

    def read(count=1):
        return [next(it) for _ in range(count * next(it))]

    rows = []
    for _ in range(n):
        lo, hi, mark = next(it), next(it), next(it)
        holes, order = read(), read()
        left, right = (read(), read(), read(2)), (read(), read(), read(2))
        rows.append(((lo, hi, mark, holes), order, (left, right)))
    assert not list(it)
    return a, b, H, rows


def serialize(d, q, trace):
    """Supply only the publicly visible fields to the Lean reader."""
    public = []
    raw = []
    for i, ((lo, hi, mark, holes), order, changes) in enumerate(trace):
        public.extend([lo, hi, mark, *vector(holes)])
        need = mark or (i + 1 < len(trace) and (holes or trace[i + 1][0][3]))
        for before, after, _ in changes:
            for rank in before + after:
                raw.extend(binary(rank, d))
        for _, _, history in changes:
            if need and q:
                raw.extend(binary(len(history) // 2, d))
                for x in history:
                    raw.extend(binary(x, d))
            else:
                assert not history
        raw.extend(order)
    return public, raw


class SweepAudit(Cases):
    def __init__(self):
        super().__init__()
        self.requests = []
        self.responses = []
        self.seen = Counter()
        self.rng = Random(617)

    def check(self, args, expected, name):
        self.requests.append(" ".join(map(str, args)))
        self.responses.append(expected)
        self.seen[name] += 1

    def sweeps(self, a, b, extent, lines, marks, bits=None, board=None):
        start = bits.i if bits else 0
        super().sweeps(a, b, extent, lines, marks, bits, board)
        index = -1 if board is None else -2
        data = list(map(int, self.rows[index].split()))
        A, B, H, trace = unpack(data)
        assert (a, b, extent) == (A, B, H)
        expected = self.expected[index]
        W = len(lines)
        d = bits.d if bits else W.bit_length()
        q = extent // (a * b)
        shapes, raw = serialize(d, q, trace)
        assert len(raw) == expected[7] * d + expected[8]
        if bits:
            assert published(bits.raw)[start : bits.i] == raw
            self.seen["stored sweep bits"] += len(raw)
        tail = self.rng.choices([0, 1], k=self.rng.randrange(1, 11))
        output = [1, *vector(tail), *expected[9:]]
        query = [0, a, b, d, H, W, *shapes]
        self.check(query + raw + tail, output, "sweeps")
        if raw:
            self.check(query + raw[:-1], [0], "truncated sweeps")
        if board is not None:
            coords = [(x, y) for x, (_, _, holes, _) in enumerate(lines) for y in holes]
            holes = [bit for p in coords for u in p for bit in binary(u, d)]
            payload = holes + raw
            request = [1, a, b, d, W, H, len(coords), len(board)]
            request.extend(int(t in marks) for t in range(W))
            request.extend(flatten(board))
            self.check(
                request + payload + tail, vector(payload) + output, "full binary boards"
            )
            self.seen["full board bits"] += len(payload)

    def padding(self):
        s = "4082008200084200802008401080100800"
        for v in range(16):
            byteword = bytes.fromhex(s[:-1] + f"{v:x}")
            accepted = ml.verify(17, 11, 2, 3, 31, byteword)
            assert accepted == (v == 0)
            self.check([2, *published(byteword)], [int(accepted)], "padding choices")


def main(command=None, cwd=None):
    cases = SweepAudit()
    cases.physical()
    cases.padding()
    print(dict(sorted(cases.seen.items())), flush=True)
    if command is None:
        command = ["lake", "env", "lean", "--run", "MarkedBitReplay.lean"]
        cwd = Path(__file__).resolve().parent / "lean"
    proc = subprocess.run(
        command,
        cwd=cwd,
        text=True,
        input="\n".join(cases.requests) + "\n",
        capture_output=True,
        check=False,
    )
    if proc.returncode:
        raise RuntimeError((proc.returncode, proc.stderr[-1000:], proc.stdout[-1000:]))
    replies = proc.stdout.splitlines()
    assert len(cases.requests) == len(replies), (
        len(cases.requests),
        len(replies),
        proc.stderr,
    )
    for i, (row, expected, answer) in enumerate(
        zip(cases.requests, cases.responses, replies)
    ):
        got = list(map(int, answer.split()))
        assert got == expected, (i, row[:1000], expected[:250], got[:250])
    print("Lean and Python agree on", len(replies), "bit-stream rows.")


if __name__ == "__main__":
    main()
