"""Regenerate the two views from the byte certificate and a physical check."""

from collections import Counter
from itertools import product
from pathlib import Path
from sys import argv

import waste_kernel as wk

import transport_assembly as asm

HERE = Path(__file__).resolve().parent
X = wk.Instance(140, 89, 8, 9, 173)
INK = "#193848"
COLORS = ("#99CCCD", "#D27A39", "#EEF2F3", "#465F79")
LABELS = (
    "64 on separators",
    "5 more along row 80",
    "94 from side orders",
    "10 filled by the tiler",
)
A, B = 140, 89
OFF = 164


class Snapshot(asm.Assembly):
    def vacancy_rows(self):
        self.borders = set(self.solution)
        super().vacancy_rows()
        self.rows = self.solution - self.borders


def need(value):
    if not value:
        raise ArithmeticError("assembly diagram disagrees with decoded geometry")


def panels():
    raw = bytes.fromhex((HERE / "assembly-140.hex").read_text("ascii"))
    need(len(raw) == 1045)
    q = Snapshot(X, raw=raw)
    tiles = set(q.complete())
    gaps = sorted(q.holes)
    need(gaps == [(80, 80), (97, 80), (114, 80), (131, 80)])
    need(q.stats["data bits"] == 8360)
    need(q.stats["variables"] == 47 and q.stats["clauses"] == 88)
    need(q.stats["logical cells"] == 11 and q.stats["fine vacancy cells"] == 3)
    lines = sorted((s.axis, s.t, s.lo, s.hi) for s in q.spans)
    need(len(lines) == 13 and all(len(s.phases) == 2 for s in q.spans))
    need({t for axis, t, l, r in lines if axis == 0} == {20, 58, 77, 96, 115})
    need({t for axis, t, l, r in lines if axis == 1} == {19, 57})
    row_ranges = sorted((l, r, y) for (l, r, d, u), dirty in q.fixed for y in dirty)
    need(row_ranges == [(78, 96, 80), (97, 115, 80), (116, 140, 80)])

    def hit(T, axis, t, lo, hi):
        x, y, w, h = T
        if axis:
            x, y, w, h = y, x, h, w
        return x <= t < x + w and y < hi and y + h > lo

    borders = {r for r in tiles if any(hit(r, *line) for line in lines)}
    rows = {
        t for t in tiles - borders if any(hit(t, 1, y, l, r) for l, r, y in row_ranges)
    }
    need(q.borders == borders and q.rows == rows)
    logic = set()
    for x, y, m, names in q.logical:
        logic.update(
            r
            for r in tiles
            if x <= r[0] <= x + m.W - r[2] and y <= r[1] <= y + m.H - r[3]
        )
    rest = tiles - borders - rows - logic
    groups = [sorted(z) for z in (borders, rows, logic, rest)]
    need(list(map(len, groups)) == [64, 5, 94, 10])
    cells = Counter(gaps)
    for s in groups:
        for x, y, w, h in s:
            need((w, h) in ((8, 9), (9, 8)))
            cells.update(product(range(x, x + w), range(y, y + h)))
    need(set(cells) == set(product(range(A), range(B))) and set(cells.values()) == {1})
    lifted = asm.decode(*X, raw)
    need(lifted and wk.check_grids(X, lifted))
    unfolded = {
        (x + i * w, y + j * h, w, h)
        for x, y, w, h, c, r in lifted
        for i, j in product(range(c), range(r))
    }
    need(unfolded == tiles)
    return groups, gaps, lines, row_ranges


def svg(groups, gaps, lines, rows):
    content = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1328 644" role="img" aria-labelledby="assembly-title assembly-info">',
        '  <title id="assembly-title">How four vacancies guide a packing of 173 rectangles</title>',
        '  <desc id="assembly-info">Two views of the same 140 by 89 board with tiles of size 8 by 9. The left view shows 64 separator tiles and five more on three short segments of row 80. The right view includes 94 tiles recovered from the orders on the sides and ten by tiling the remaining cells. Four enlarged dots mark the vacant squares in row 80.</desc>',
        '  <rect width="1328" height="644" fill="#fcfdfd"/>',
        '  <g font-family="Arial,Helvetica,sans-serif" fill="' + INK + '">',
    ]

    def line(x, y, u, v, width, col):
        content.append(
            f'    <path d="M{x} {y}L{u} {v}" stroke="{col}" stroke-width="{width}"/>'
        )

    def label(x, y, s, n=22, align="middle", weight=400):
        content.append(
            f'    <text x="{x}" y="{y}" font-size="{n}" font-weight="{weight}" text-anchor="{align}">{s}</text>'
        )

    def box(x, y, w, h, color, edge=INK, width=1.4):
        content.append(
            f'    <rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{color}" stroke="{edge}" stroke-width="{width}"/>'
        )

    for sheet, left in enumerate((56, 712)):
        label(
            left + 280,
            46,
            ("Thirteen separators and row 80", "The completed packing")[sheet],
            30,
            weight=700,
        )
        box(left, 112, 560, 356, "white")
        for category, cells in enumerate(groups[:2] if not sheet else groups):
            for x, y, w, h in cells:
                box(left + 4 * x, 468 - 4 * (y + h), 4 * w, 4 * h, COLORS[category])
        box(left, 112, 560, 356, "none", width=2.6)
        if not sheet:

            def segment(x, y, u, v, color, left=left):
                for width, col in ((5.2, "#ffffff"), (3.3, color)):
                    line(
                        left + 4 * x, 468 - 4 * y, left + 4 * u, 468 - 4 * v, width, col
                    )

            for axis, t, lo, hi in lines:
                if axis:
                    segment(lo, t + 0.5, hi, t + 0.5, "#145457")
                else:
                    segment(t + 0.5, lo, t + 0.5, hi, "#145457")
                    j = left + 4 * t + 2
                    line(j, 105, j, 112, 1.5, INK)
                    label(j, 95, t)
            for y in (19, 57):
                j = 468 - 4 * y - 2
                line(left - 7, j, left, j, 1.5, INK)
                label(left - 14, j + 7, y, align="end")
            for l, r, y in rows:
                segment(l, y + 0.5, r, y + 0.5, "#993B12")
            label(left + 575, 153, "80", 22, align="start")
        else:
            label(left + 280, 95, "140 × 89 pallet, 8 × 9 tiles", 23)
        for x, y in gaps:
            content.append(
                f'    <circle cx="{left + 4 * x + 2}" cy="{466 - 4 * y}" r="6.8" fill="#101B21" stroke="white" stroke-width="2.2"/>'
            )
    for k, (name, color) in enumerate(zip(LABELS, COLORS)):
        x = 56 + (k % 2) * 656
        y = 507 + (k // 2) * 51
        box(x, y, 36, 27, color)
        label(x + 53, y + 24, name, 28, align="start", weight=600)
    label(
        664,
        624,
        "Each dark dot marks one vacant square. The dots are enlarged for visibility.",
        22,
    )
    return "\n".join(content + ["  </g>", "</svg>", ""])


def tikz(groups, gaps, lines, rows):
    out = [r"\begingroup"]
    for n, col in enumerate((*COLORS, INK, "#145457", "#993B12", "#101B21")):
        out.append(r"\definecolor{asm" + str(n) + "}{HTML}{" + col[1:] + "}")
    out.extend(
        [
            r"\begin{tikzpicture}[x=.00302\linewidth,y=.00302\linewidth,",
            r"  font=\footnotesize,text=asm4,draw=asm4,line join=round,",
            r"  asmtile/.style={draw=asm4,line width=.32pt},",
            r"  asmline/.style={draw=asm5,line width=.95pt,",
            r"    preaction={draw=white,line width=1.75pt}}]",
        ]
    )

    def group(idx):
        z = groups[idx]
        out.append(r"\foreach \tx/\ty/\tw/\th in {")
        for k in range(0, len(z), 5):
            data = ",".join("/".join(str(v) for v in rect) for rect in z[k : k + 5])
            out.append("  " + data + ("," if k + 5 < len(z) else "}"))
        out.append(
            r"  \draw[asmtile,fill=asm"
            + str(idx)
            + r"] (\tx,\ty) rectangle ++(\tw,\th);"
        )

    out.append(r"\def\asmRead{%")
    group(0)
    group(1)
    out.append("}")
    out.extend(
        [
            r"\def\asmMarks{%",
            r"  \draw[line width=.65pt] (0,0) rectangle (140,89);",
            r"  \foreach \tx in {80,97,114,131}",
            r"    \filldraw[draw=white,line width=.7pt,fill=asm7] (\tx+.5,80.5) circle[radius=2.25pt];",
            r"}",
            r"\node[font=\small\bfseries] at (70,106) {Thirteen separators and row 80};",
            r"\asmRead",
        ]
    )
    for axis, t, l, r in lines:
        if axis:
            s = f"({l},{t}.5)--({r},{t}.5)"
        else:
            s = f"({t}.5,{l})--({t}.5,{r})"
        out.append(r"\draw[asmline] " + s + ";")
    for l, r, y in rows:
        out.append(r"\draw[asmline,draw=asm6] " + f"({l},{y}.5)--({r},{y}.5);")
    out.extend(
        [
            r"\asmMarks",
            r"\foreach \tx in {20,58,77,96,115}{",
            r"  \draw (\tx+.5,89)--++(0,2);",
            r"  \node[inner sep=0pt] at (\tx+.5,96) {\tx};",
            r"}",
            r"\foreach \ty in {19,57}{",
            r"  \draw (-2,\ty+.5)--(0,\ty+.5);",
            r"  \node[anchor=east,inner sep=0pt] at (-4,\ty+.5) {\ty};",
            r"}",
            r"\node[anchor=west,inner sep=0pt] at (144,80.5) {80};",
            r"\begin{scope}[shift={(164,0)}]",
            r"\node[font=\small\bfseries] at (70,106) {The completed packing};",
            r"\node at (70,96) {$140\times89$ pallet, $8\times9$ tiles};",
            r"\asmRead",
        ]
    )
    group(2)
    group(3)
    out.extend([r"\asmMarks", r"\end{scope}"])
    for i, name in enumerate(LABELS):
        x, y = 6 + OFF * (i % 2), -12 - 12 * (i // 2)
        out.append(
            r"\draw[asmtile,fill=asm"
            + str(i)
            + "] "
            + f"({x},{y - 3}) rectangle ++(8,6);"
        )
        out.append(
            r"\node[anchor=west,font=\small,inner sep=0pt] at "
            + f"({x + 12},{y})"
            + " {"
            + name
            + "};"
        )
    out.extend([r"\end{tikzpicture}", r"\endgroup"])
    return "\n".join(out) + "\n"


def main():
    if argv[1:] not in ([], ["--write"], ["--check"]):
        raise SystemExit("usage: assembly_figure.py [--write|--check]")
    data = panels()
    for suffix, body in ((".svg", svg(*data)), (".tikz", tikz(*data))):
        file = HERE / ("assembly-example" + suffix)
        if argv[1:] == ["--write"]:
            file.write_text(body, encoding="utf-8")
        need(file.read_bytes() == body.encode())
    print("173 tiles | 64 + 5 + 94 + 10 | four isolated gaps in row 80")


if __name__ == "__main__":
    main()
