"""Check displayed cells, hits and boards against their definitions."""

import re
from collections import Counter
from itertools import combinations
from pathlib import Path

from audit_track_bounds import EXAMPLES, board
from track_arrays import full, layered


def values(line):
    return tuple(map(int, re.findall(r"[0-9]+", line.replace("\\,", ""))))


def sweep(rows, width, height):
    packets = []
    area = 0
    for i, row in enumerate(rows):
        y0 = 0
        for x, y, w, h in row:
            assert 0 <= x <= width - w and y == y0 and y + h <= height
            packets.append((x, y, x + w, y + h))
            area += w * h
            y0 = y + h
        assert y0 == height
    for (x, y, X, Y), (u, v, U, V) in combinations(packets, 2):
        assert X <= u or U <= x or Y <= v or V <= y
    return len(packets), width * height - area


def check(tex):
    rows = []
    lines = tex.splitlines()
    for line in lines:
        if line.startswith(r"\lane{"):
            n, body, shift, label = re.findall(r"\{([^{}]*)\}", line)
            assert int(n) == len(rows) == int(label) - 1
            row = [tuple(map(int, g.split("/"))) for g in body.split(",")]
            assert int(shift) == row[0][0]
            rows.append([(x + 5 * int(n), y, w, h) for x, y, w, h in row])
    assert len(rows) == 8
    for i, seq in enumerate(layered(3, 3, 1, 3, 1)):
        y = 0
        for j, (b, x) in enumerate(seq):
            assert rows[i][j] == (5 * i + x, y, 5 + b, 4 + b)
            y += 4 + b
    assert [(y, y + h) for x, y, w, h in rows[3] if w == 6] == [
        (16, 21),
        (33, 38),
        (38, 43),
    ]
    print("Figure 1, packets and unused area", sweep(rows, 43, 43))
    for s, h, want in ((3, 1, 1), (21, 8, 1), (8, 3, 1), (11, 4, 5), (5, 2, -1)):
        assert s * s + h * h - 3 * s * h == want
    print("Figure 2, five quadratic values")
    arrays = full(3, 8, 3, True)
    tables = [values(x) for x in lines if x.startswith(r"\smalltable{")]
    assert len(tables) == 3
    for i, (_, n, *digits) in enumerate(tables):
        assert i == n
        seen = {(u, x): color for u, x, color in arrays[i]}
        # values removes a minus sign, so verify the blank positions separately.
        raw = next(x for x in lines if x.startswith(r"\smalltable{" + str(5 * i) + "}"))
        assert digits == [abs(seen.get(divmod(j, 3), -1)) for j in range(9)]
        assert list(map(int, re.findall(r"-?[0-9]+", raw)))[2:] == [
            seen.get(divmod(j, 3), -1) for j in range(9)
        ]
    incidence = {(i, c) for i, row in enumerate(arrays) for _, _, c in row}
    edge = next(x for x in lines if x.startswith(r"\foreach \u/\v in {"))
    assert incidence == {tuple(map(int, p)) for p in re.findall(r"(\d+)/(\d+)", edge)}
    print("Figure 3, incidences", len(incidence))
    miss = tex[tex.index(r"\section{Marking long") :].split(r"\end{figure}", 1)[0]
    forced = {tuple(map(int, p)) for p in re.findall(r"(\d+)/(\d+)/(?=[12][,}])", miss)}
    marks = {
        (int(x), int(y)): int(n) for x, y, n in re.findall(r"(\d+)/(\d+)/(\d+)", miss)
    }
    deleted = {
        (int(x), int(y))
        for x, y in re.findall(
            r"(\d+)/(\d+)", miss.split(r"\foreach \x/\y in {", 1)[1].split("}", 1)[0]
        )
    }
    hits = Counter()
    prior = 0
    for v in range(2, -1, -1):
        for j in range(11):
            if (j, v) in deleted:
                prior += 1
                continue
            p = (2 - v) * 12 - prior
            assert 0 <= p <= 20
            for a in range(3):
                Y = v * 4 + prior
                if j == Y - (5 * a < Y) - (5 * a + 1 < Y):
                    hits[j, v] += 1
    assert (
        prior == 4
        and hits == marks
        and sum(hits.values()) == 8
        and forced == set(marks)
    )
    print("Figure 4, hits", sum(hits.values()))
    table = tex.split(r"\begin{array}{rrrrr|rr|rrr}")[1].split(r"\end{array}")[0]
    listed = [values(row) for row in table.splitlines() if len(values(row)) == 10]
    assert len(listed) == len(EXAMPLES)
    for (k, s, h, t, d), line in zip(EXAMPLES, listed, strict=True):
        P = board(k, s, h, t, d)
        assert line == (k, s, h, t, d, P.a, P.b, P.count, P.height, P.minimum)
    print("Displayed thresholds", len(listed))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    check(Path(__file__).with_name("track-bound.tex").read_text())
