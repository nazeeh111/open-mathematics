"""Draw what a marked-line certificate supplies, and what the tiler adds."""

from pathlib import Path
from sys import argv

import marked_lines as ml
import waste_kernel as wk

X = (17, 11, 2, 3, 31)
WORD = bytes.fromhex("4082008200084200802008401080100800")


def panels():
    plan = wk.reduce_pallet(*X)
    scheme = ml.Scheme.make(plan.core)
    raw = ml.Bits(scheme.d, WORD)
    holes, cells = ml.record(scheme, raw)
    saved = set(cells.values())
    grids = ml.decode(*X, WORD)
    if not grids or not wk.check_grids(wk.Instance(*X), grids):
        raise ArithmeticError("the completed board failed")
    tiles = set()
    for x, y, w, h, c, r in grids:
        for i in range(c):
            for j in range(r):
                tiles.add((x + i * w, y + j * h, w, h))
    vertical = {t for t in tiles if any(t[0] <= q < t[0] + t[2] for q in (5, 11))}
    horizontal = {
        t for t in tiles if t[1] <= 2 < t[1] + t[3] and 6 <= t[0] and t[0] + t[2] <= 11
    }
    if not (
        len(tiles) == 31
        and len(vertical) == 10
        and len(horizontal) == 2
        and holes == {(8, 2)}
        and saved == vertical | horizontal
        and raw.i == 132
    ):
        raise ArithmeticError("line records disagree with physical tiles")
    return vertical, horizontal, tiles - saved


def draw():
    v, h, rest = panels()
    ink = "#173745"
    page = [
        """<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1080 486" role="img" aria-labelledby="title desc">
  <title id="title">One vacancy and twelve tiles determine what remains to tile</title>
  <desc id="desc">On a 17 by 11 pallet, the two marked columns meet ten tiles. The short horizontal segment locates two more. The black cell stays empty. The verifier completes the remaining nineteen tiles on the right.</desc>
  <rect width="1080" height="486" fill="#f8faf9"/>
  <g font-family="Arial, Helvetica, sans-serif" text-anchor="middle" fill="#173745">"""
    ]

    def rect(x, y, w, h, color, edge=ink, stroke=1.45):
        page.append(
            f'    <rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{color}" stroke="{edge}" stroke-width="{stroke}"/>'
        )

    def text(x, y, t, pt=26, bold=400):
        page.append(
            f'    <text x="{x}" y="{y}" font-size="{pt}" font-weight="{bold}">{t}</text>'
        )

    for left, complete in ((41, False), (580, True)):
        text(
            left + 229.5, 53, "After decoding" if not complete else "After completion", 32, 700
        )

        def box(x, y, w, h, color, edge=ink, stroke=1.45):
            rect(left + 27 * x, 92 + 27 * (11 - y - h), 27 * w, 27 * h, color, edge, stroke)

        for x in range(17):
            for y in range(11):
                box(x, y, 1, 1, "white", "#d2dde2", 0.85)
        if complete:
            for t in sorted(rest):
                box(*t, "#e3ebf0")
        for group, color in ((v, "#81c7c9"), (h, "#f9d18e")):
            for t in sorted(group):
                box(*t, color)
        if not complete:
            for x in (left + 148.5, left + 310.5):
                page.append(
                    f'    <path d="M{x} 80 V401" fill="none" stroke="{ink}" stroke-width="3.3" stroke-dasharray="7 5"/>'
                )
            page.append(
                f'    <path d="M{left + 162} 321.5 h135" fill="none" stroke="{ink}" stroke-width="3.3" stroke-dasharray="7 5"/>'
            )
        box(8, 2, 1, 1, ink)
        box(0, 0, 17, 11, "none", ink, 2.6)
        text(
            left + 229.5,
            446,
            "10 + 2 tiles and one gap" if not complete else "19 more tiles make 31",
            26,
            600,
        )
    return "\n".join(page + ["  </g>", "</svg>", ""])


if __name__ == "__main__":
    path = Path(__file__).with_name("marked-example.svg")
    if argv[1:] == ["--write"]:
        path.write_text(draw(), encoding="utf-8")
    elif argv[1:] and argv[1:] != ["--check"]:
        raise SystemExit("usage: marked_figure.py [--write | --check]")
    if path.read_bytes() != draw().encode("utf-8"):
        raise SystemExit("illustration mismatch")
    print("132 data bits | 12 reserved | 19 completed | one vacancy at (8,2)")
