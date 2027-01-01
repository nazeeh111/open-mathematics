"""Render both 24-tile examples from the published 92-bit word."""

from pathlib import Path

from least_waste import decode
from waste_kernel import Instance, check_grids


def drawing():
    word = bytes.fromhex(Path(__file__).with_name("least-wheel.hex").read_text("ascii"))
    parts = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="740" height="414" viewBox="0 0 740 414" role="img" aria-labelledby="title desc">',
        '<title id="title">One certificate for two square pallets</title>',
        '<desc id="desc">Each board contains four groups of six tiles. The red central gap shrinks from four by four to one by one when the tile sides change from 14 and 19 to 3 and 4. Each square is shown at its own scale.</desc>',
        '<rect width="740" height="414" fill="#fbfaf6"/>',
        '<g font-family="system-ui, sans-serif" text-anchor="middle" fill="#142e42">',
    ]
    for center, wall, a, b in [(188, 80, 14, 19), (552, 17, 3, 4)]:
        task = Instance(wall, wall, a, b, 24)
        grids = decode(*task, word)
        if not grids or len(grids) != 4 or not check_grids(task, grids):
            raise ValueError("certificate did not give the expected four grids")
        hole = 3 * a - 2 * b
        if hole**2 != task.waste:
            raise ValueError("unexpected central gap")
        parts += [
            f'<text x="{center}" y="37" font-size="23" font-weight="650">{wall} × {wall} pallet</text>',
            f'<svg x="{center - 144}" y="56" width="288" height="288" viewBox="0 0 {wall} {wall}">',
            f'<rect width="{wall}" height="{wall}" fill="#ad361c"/>',
            f'<g stroke="#173347" stroke-width="{wall / 240:.6f}">',
        ]
        for x, y, w, h, m, n in grids:
            color = "#a5d1cf" if w == a else "#f5d994"
            if m * n != 6:
                raise ValueError("a grid should have six tiles")
            for j in range(n):
                for i in range(m):
                    x0, y0 = x + i * w, y + j * h
                    if x0 < 3 * a and x0 + w > 2 * b and y0 < 3 * a and y0 + h > 2 * b:
                        raise ValueError("tile meets the central gap")
                    parts.append(
                        f'<rect x="{x0}" y="{wall - y0 - h}" width="{w}" height="{h}" fill="{color}"/>'
                    )
        parts += [
            "</g></svg>",
            f'<text x="{center}" y="384" font-size="20">{a} × {b} tiles<tspan fill="#93331a" font-weight="650"> · {hole} × {hole} gap</tspan></text>',
        ]
    parts.append("</g></svg>")
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    print(drawing(), end="")
