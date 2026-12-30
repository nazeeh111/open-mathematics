"""Parse both vector figures and check their rows against the reader."""

import re
from pathlib import Path

from audit_stretch import expand
from track_stretch import Neighbor
from track_stretch_code import family, lookup, write


def main():
    text = Path(__file__).with_name("track-stretch.tex").read_text()
    R = Neighbor(3, 5, 2, 8, 3)
    P = family(2)
    code = write(P.upper, P.height, P.a, P.b, P.count, P)
    assert len(code) == 91
    rows = re.findall(r"\\packetlane\{(\d+)\}\{([^}]+)\}", text)
    assert len(rows) == R.t and [int(i) for i, _ in rows] == list(range(R.t))
    idx = 0
    for i, run in enumerate(rows):
        data = run[1]
        pos = y = longs = 0
        for fields in data.split(","):
            start, end, b, offset = map(int, fields.split("/"))
            assert start == pos and start < end
            width, height, cols = (P.a, P.b, P.p) if b else (P.b, P.a, P.q)
            for r in range(start, end):
                assert R.packet(i, r) == (b, offset, longs)
                x = i * P.q * P.b + offset
                for j in range(cols):
                    got = lookup(P.upper, P.height, P.a, P.b, P.count, code, idx)
                    assert got == (x + j * width, y, width, height)
                    if idx == 3000:
                        assert (i, r, longs, j, offset) == (8, 11, 3, 8, 3)
                    idx += 1
                y += height
                longs += b
            pos = end
        assert y == P.height and longs == P.s and pos == P.f + P.s
    assert idx == P.count
    print("Figure 1", len(rows), "lanes", idx, "addresses")
    cells = re.findall(r"\\stripcells\{(\d+)\}\{[^}]+\}\{([^}]+)\}", text)
    assert len(cells) == 24
    n = 0
    for col, T in [(0, R.table.lo.lo), (8, R.table.lo), (20, R.table)]:
        arr = [z for x, z in cells if int(x) == col]
        labels = expand(T)[0]
        assert len(arr) == len(labels) * R.k
        for k, data in enumerate(arr):
            c, u = divmod(k, R.k)
            width = T.h + T.adj * (u == T.end and c == ({0: 0, 8: 1, 20: 1}[col]))
            fields = data.split(",")
            assert len(fields) == width
            for x, pair in enumerate(fields):
                letter, y = pair.split("/")
                assert x == int(y)
                actual = next(
                    (chr(65 + w) for v, z, w in labels[c] if v == u and z == x), "X"
                )
                assert actual == letter
                n += 1
    print("Figure 2", len(cells), "rows", n, "entries")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
