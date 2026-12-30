"""Read the article tables back into Python and check the geometric figure."""
import re
from itertools import groupby
from pathlib import Path

import repeated_blocks as b


def entries(source, section):
    region = source.split(r"\label{tab:" + section + "}", 1)[1]
    region = region.split(r"\end{tabular}", 1)[0]
    for row in region.splitlines():
        if "&" not in row or "Name &" in row or r"\(" in row:
            continue
        tops = row.split(r"\\", 1)[0]
        cells = re.sub(r"\\texttt\{([A-Za-z0-9]+)\}", r"\1", tops)
        yield [cell.strip() for cell in cells.split("&")]


def tables(source):
    words = {}
    for row in entries(source, "words"):
        assert len(row) == 6
        for key, value in zip(row[::2], row[1::2]):
            if key:
                assert key not in words
                words[key] = value
    assert words == b.WORDS
    lanes = {}
    for key, delta, symbols in entries(source, "blocks"):
        if key:
            t = int(key)
            assert t not in lanes
            lanes[t] = [int(delta), ""]
        lanes[t][1] += symbols
    assert list(lanes) == list(b.BLOCKS)
    marks = {t: [] for t in (2, 5, 13, 21, 50, 166)}
    for row in entries(source, "cuts"):
        assert len(row) == 14
        for start in (0, 7):
            y = int(row[start])
            for t, cell in zip(marks, row[start + 1:start + 7]):
                if cell:
                    marks[t].append((y, int(cell)))
    for t, (d, seq, weights) in b.BLOCKS.items():
        assert lanes[t] == [d, seq]
        assert tuple(sorted(marks[t if t <= 50 else 166])) == weights
    print("Dictionary", len(words), "lane entries", sum(lanes), "weight entries",
          sum(map(len, marks.values())))


def figure(source):
    body = source.split(r"\label{fig:block}", 1)[0]
    panels = re.findall(r"\\begin\{scope\}(.+?)\\end\{scope\}", body, flags=re.S)
    assert len(panels) == 2
    for v, data in enumerate(panels):
        a = 12 + 63 * v
        H = a * (20 + 103 * v) + (a + 1) * (11 + 63 * v)
        expected = []
        for i, lane in enumerate(b._seed(5)):
            Y = 0
            for (left, large), packet in groupby(lane, key=lambda p:p[:2]):
                col = i * 4 + left
                high = Y + sum((a + large) * (1 + v * m) for _, _, m in packet)
                expected.append((col, Y, col + 4 + large, high, large))
                Y = high
            assert Y == H
        literal = re.findall(
            r"\\filldraw\[run,fill=([a-z]+)\] \((\d+),([\d.]+)\) rectangle "
            r"\((\d+),([\d.]+)\)", data
        )
        assert len(literal) == len(expected)
        for row, reference in zip(literal, expected):
            color, x, y, z, w = row
            a0, b0, c0, d0, flag = reference
            assert (int(x), int(z)) == (a0, c0)
            assert abs(float(y) - 5.05 * b0 / H) < 0.000051
            assert abs(float(w) - 5.05 * d0 / H) < 0.000051
            assert color == ("bluegray" if flag else "wheat")
        print("panel", v, "height", H, "plotted runs", len(literal))
    assert 8 * 245 - 21 * 93 == 7 and 29 * 93 - 11 * 245 == 2
    assert 12 + 4 == 11 + 5 and 12 - (5 - 4) == 11


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    source = Path(__file__).with_name("repeated-blocks.tex").read_text()
    tables(source)
    figure(source)
