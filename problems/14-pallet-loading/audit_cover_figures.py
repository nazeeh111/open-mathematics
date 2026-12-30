"""Check the printed packet data, the deletion tables and examples."""

import re
from collections import Counter
from pathlib import Path

from audit_short_covers import check_rows, explicit
from short_covers import _Block, decide


def check():
    raw = Path(__file__).with_name("short-covers.tex").read_text()
    rows = re.findall(r"^\\showlane\{(\d+)\}\{([0-9,/]+)\}", raw, flags=re.MULTILINE)
    d, streams = explicit(3, 2, 4, 2, 3)
    assert d == 9 and len(rows) == len(streams) == 25
    seen = set()
    for i, runs in rows:
        i = int(i)
        assert i not in seen
        seen.add(i)
        jobs = []
        y = 0
        for item in runs.split(","):
            Y, n, long, off = map(int, item.split("/"))
            assert Y == y and n > 0 and long in (0, 1)
            jobs.extend([(long, off)] * n)
            y += n * (11 + long)
        assert y == 340 and jobs == streams[i]
    check_rows(3, 2, 4, 9, streams)
    boxes = []
    for i, lane in enumerate(streams):
        y = 0
        for v, k in lane:
            x = 19 * i + 3 * k
            box = x, y, x + 19 + 3 * v, y + 11 + v
            assert 0 <= x < box[2] <= 502 and 0 <= y < box[3] <= 340
            for a, b, A, B in boxes:
                assert box[2] <= a or A <= x or box[3] <= b or B <= y
            boxes.append(box)
            y = box[3]
    assert len(boxes) == 750
    print("Figure 1", len(boxes), "packets, all pairs disjoint")
    # The repeated round has one assigned packet in each layer.
    assert "{7/0,6/1,5/2,3/2,2/3}" in raw
    print("Figure 2, no upward increase in lane number, repeat at r+2")
    assert (
        "{0,...,5}" in raw
        and "{6,7,8}" in raw
        and "{1,...,4}" in raw
        and "{5,...,8}" in raw
    )
    b = _Block(3, 2, 4, 2, 3)
    holes = [b.holes(i) for i in range(4)]
    assert holes == [[(3, 1, 6)], [(2, 7, 3), (3, 1, 1)], [(2, 2, 4)], [(1, 6, 4)]]
    print("Figure 3, deleted intervals", holes)
    counts = Counter()
    for z in range(-6, 2):
        counts[z] = (
            b.Pprefix(1 - z) - b.Pprefix(-z),
            b.Rprefix(1 - z) - b.Rprefix(-z),
            b.simple(z, b.f + 1),
            b.through(z) - b.through(z - 1),
        )
    for name, series in zip(("P_z", "R_z", "Q_z", "T_z"), zip(*counts.values())):
        line = "&".join(map(str, [name, *series, sum(series)]))
        assert line in raw, line
    print("All 8 layer counts agree.")
    rows = re.findall(
        r"^ (\d+)&(\d+)&(\d+)&(\d+)&(\d+)&(\d+)&(\d+)&(\d+)&(\d+)",
        raw.replace(r"\,", ""),
        flags=re.MULTILINE,
    )
    assert len(rows) == 4
    for row in rows:
        K, h, J, t, a, b, W, H, N = map(int, row)
        p = decide(W, H, a, b, N).witness
        assert (p.K, p.h, p.J, p.t, p.width, p.height, p.count) == (K, h, J, t, W, H, N)
        assert not decide(W - 1, H, a, b, N).fits
        print("Table", (K, h, J, t), "threshold", W)


if __name__ == "__main__":
    check()
