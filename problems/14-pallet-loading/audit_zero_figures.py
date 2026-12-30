"""Check the printed examples, grid corners, run table and ceiling exceptions."""

import re
from itertools import pairwise
from pathlib import Path

from zero_width import _RUNS, Family, bounds, decide, lookup, verify


def printed_rows(text):
    part = text.split(r"\label{tab:small}")[1].split(r"\end{array}")[0]
    records = {}
    for row in part.splitlines():
        if not row.strip() or not row[0].isdigit():
            continue
        cells = row.removesuffix(r"\\").split("&")
        for source, terms in zip(cells[::2], cells[1::2]):
            if not source.strip():
                continue
            listed = re.findall(r"(\d+)\\t([AB])_\{(\d)\}", terms)
            i = int(source)
            assert i not in records
            records[i] = " ".join("".join(fields) for fields in listed)
    assert tuple(records[i] for i in range(19)) == _RUNS
    lanes = []
    for row in _RUNS:
        y = 0
        parts = []
        sizes = {"A": 0, "B": 0}
        for token in row.split():
            kind = token[-2]
            L = int(token[:-2])
            offset = int(token[-1])
            sizes[kind] += L
            z = y + L * (232 if kind == "A" else 243)
            right = offset + (kind == "B")
            assert 0 <= offset <= right <= 7
            parts.append((y, z, offset, right))
            y = z
        assert y == 7545 and sizes == {"A": 21, "B": 11}
        lanes.append(parts)
    sizes = []
    for lane, next_lane in pairwise(lanes):
        vals = [
            r - l
            for y, z, _, r in lane
            for y1, z1, l, _ in next_lane
            if y < z1 and z > y1
        ]
        assert max(vals) == 0
        sizes.append(len(vals))
    raw = "(" + ",".join(str(n) for n in sizes) + ")"
    assert raw in text
    print("Printed schedule", len(lanes), "lanes", sum(sizes), "intersections")


def check_opening(text):
    F = Family(8, 15, 2)
    P = F.full
    assert (F.left, P.base, P.base + F.onset, F.right, P.height, P.count) == (
        25153,
        25155,
        25160,
        25163,
        2847,
        4589,
    )
    assert P.base * P.height - (P.count - 1) * P.a * P.b == 2193
    yvals = text.split(r"\foreach \x/\y in {")[1].split("}")[0].split(",")
    assert len(yvals) == 11
    for j, pair in enumerate(yvals):
        k, up = map(int, pair.split("/"))
        assert k == j
        n = 4587 + up
        raw = 25153 + j, 2847, 121, 129
        assert bounds(*raw) == (n, n)
        assert decide(*raw, n + 1) == (False, None)
        assert verify(*raw, n, "1")
        assert not verify(*raw, n + 1, "1")
        if j <= 2:
            x, y, w, z = lookup(*raw, n, "1", 3000)
            assert 0 <= x < x + w <= raw[0] and 0 <= y < y + z <= raw[1]
    parts = re.findall(r"\\gridblock(?:\{\d+\}){6}", text)
    assert len(parts) == 5
    rects = []
    number = 0
    for part in parts:
        x, y, w, h, cols, rows = map(int, re.findall(r"\d+", part))
        assert {w, h} == {121, 129}
        X = x + w * cols
        Y = y + h * rows
        assert 0 <= x < X <= 3863 and 0 <= y < Y <= 2847
        assert all(z <= x or X <= a or u <= y or Y <= b for a, b, z, u in rects)
        rects.append((x, y, X, Y))
        number += cols * rows
    assert number == 704
    assert (P.base % P.b, P.base // P.b) == (0, 195)
    assert divmod(P.base, P.a) == (207, 108)
    print("Width entries", len(yvals), "grid tiles", number)


def exceptions():
    count = 0
    gaps = 0
    changed = 0
    for s in range(5, 161):
        for q in range(s + 4, 2 * s):
            for e in (1, 2):
                F = Family(s, q, e)
                P = F.full
                t = q - e
                lo = (s * t + s + q - 3) // (s + q - 2)
                hi = ((s + 1) * t + s + q - 1) // (s + q)
                assert 0 <= hi - lo <= 1
                assert lo <= P.necessary <= F.onset <= hi
                if q == 2 * s - 1:
                    d = (
                        (2 * s + 2) // 3
                        + (e == 1 and s % 3 == 0 and s >= 12)
                        - (e == 2 and s in (5, 8, 11))
                    )
                    assert F.onset == P.necessary == d
                if P.necessary < F.onset:
                    gaps += 1
                    assert (
                        decide(P.base + P.necessary, P.height, P.a, P.b, P.count)
                        is None
                    )
                changed += F.shifted
                count += 1
    print("Ceiling tests", count, "unresolved onsets", gaps, "shifted", changed)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    source = Path(__file__).with_name("zero-width.tex").read_text()
    printed_rows(source)
    check_opening(source)
    exceptions()
