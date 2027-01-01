"""Reproduce the 22 by 22 counterexample and its two residue tables."""

from itertools import product
from pathlib import Path
from sys import argv


def drawing():
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 860 390" role="img" aria-labelledby="title desc">',
        '  <title id="title">Twenty-four tiles fit on a 22 by 22 pallet</title>',
        '  <desc id="desc">Four arrays of six tiles turn around a two by two gap. '
        "The four empty cells use column and row residues 2 and 3 modulo 4. "
        "The other tied choice would use residues 0 and 1.</desc>",
        '  <rect width="860" height="390" fill="#f7f9f7"/>',
        '  <g font-family="Arial, Helvetica, sans-serif" text-anchor="middle" fill="#173745">',
    ]

    def text(x, y, t, size=22, w=400):
        lines.append(
            f'    <text x="{x}" y="{y}" font-size="{size}" font-weight="{w}">{t}</text>'
        )

    def box(x, y, u, v, fill, stroke=1.4):
        lines.append(
            f'    <rect x="{x}" y="{y}" width="{u}" height="{v}" fill="{fill}" stroke="#254959" stroke-width="{stroke}"/>'
        )

    text(172, 40, "The 24-tile packing", 26, 700)
    text(595, 40, "Which four cells can be empty?", 26, 700)
    gap = "#b84030"
    vacant = set(product(range(22), repeat=2))
    n = 0
    for x, y, w, h in ((0, 0, 5, 4), (10, 0, 4, 5), (12, 10, 5, 4), (0, 12, 4, 5)):
        for i, j in product(range(2 if w == 5 else 3), range(3 if w == 5 else 2)):
            l, d = x + i * w, y + j * h
            n += 1
            box(
                40 + 12 * l,
                62 + 12 * (22 - d - h),
                12 * w,
                12 * h,
                "#f6dfae" if w == 5 else "#8bc6c9",
            )
            for cell in product(range(l, l + w), range(d, d + h)):
                vacant.remove(cell)
    if n != 24 or vacant != set(product((10, 11), repeat=2)):
        raise ArithmeticError("incorrect pinwheel")
    for x, y in sorted(vacant):
        box(40 + 12 * x, 62 + 12 * (21 - y), 12, 12, gap, 1)
    text(172, 366, "22 × 22 pallet", 23, 600)
    actual = {(x % 4, y % 4) for x, y in vacant}
    for origin, caption, on in (
        (385, "Ruled out", set(product((0, 1), repeat=2))),
        (625, "Used here", actual),
    ):
        for i in range(4):
            text(origin + 21 + 42 * i, 276, i, 20)
            text(origin - 18, 84 + 42 * (3 - i) + 28, i, 20)
            for j in range(4):
                box(
                    origin + 42 * i,
                    84 + 42 * (3 - j),
                    42,
                    42,
                    gap if (i, j) in on else "#ffffff",
                )
        text(origin + 84, 313, caption, 23, 700)
    text(590, 366, "Column and row residues modulo 4", 22)
    return "\n".join(lines + ["  </g>", "</svg>", ""])


if __name__ == "__main__":
    p = Path(__file__).with_name("pinwheel.svg")
    if argv[1:] == ["--write"]:
        p.write_text(drawing(), encoding="utf-8")
    elif argv[1:] and argv[1:] != ["--check"]:
        raise SystemExit("usage: pinwheel_figure.py [--check | --write]")
    if p.read_bytes() != drawing().encode("utf-8"):
        raise SystemExit("illustration mismatch")
    print("Checked all 24 rectangles, four vacancies and both residue tables.")
