"""Draw the receiver comparison from the two archived trial solutions.

Run python -B tools/receiver.py with Pillow and NumPy in the project root.
"""

import json
from math import cos, prod, radians, sin

from cover import BASE, P, S, copper, face, gold, gray, ink, paper, sea, teal, white
from PIL import Image, ImageDraw

width, height = 1096, 493
pic = Image.new("RGB", (width * S, height * S), paper)
d = ImageDraw.Draw(pic)
trial = json.loads((BASE / "benchmarks/twins.json").read_text())
check = json.loads((BASE / "proofs/sweep.json").read_text())
a, b = map(int, check["suggested_degrees"].split("/"))
fine = a / b
good = "#74e5c6"
warm = "#f5ac6d"


def text(x, y, word, size, color, style="body", anchor="lm"):
    font = face(size, style)
    pos = P((x, y))
    l, t, r, b = d.textbbox(pos, word, font=font, anchor=anchor)
    assert l >= 0 and t >= 0 and r <= width * S and b <= height * S, word
    d.text(pos, word, font=font, fill=color, anchor=anchor)


def line(points, color, size=1):
    d.line([P(q) for q in points], fill=color, width=round(size * S), joint="curve")


def dot(x, y, r, fill, edge=None, size=1):
    d.ellipse(
        P((x - r, y - r, x + r, y + r)), fill=fill, outline=edge, width=max(1, round(size * S))
    )


def sample(values, angle):
    j = int(angle)
    z = 0j
    for k in range(-3, 5):
        t = prod((angle - j - h) / (k - h) for h in range(-3, 5) if k != h)
        z += t * complex(*values[(j + k) % 360])
    return z


def margin(angle):
    return 1e6 * (abs(sample(trial["rival"], angle) - sample(trial["disk"], angle)) - 0.05389)


def draw():
    d.rectangle(P((0, 0, 441, height)), fill=sea)
    text(24, 30, "ONE PLANE WAVE", 14, white, "bold")
    text(415, 30, "k = 3.5", 14, "#c1d6d3", "mono", "rm")
    cx, cy = 219, 235

    def polar(angle, r):
        return cx + r * cos(radians(angle)), cy - r * sin(radians(angle))

    for a in range(0, 360, 3):
        line(
            [polar(a, 152), polar(a, 161 if a % 30 == 0 else 155)],
            "#7c9999" if a % 30 == 0 else "#466263",
            1,
        )
    for angle in (0, 90):
        line([polar(angle, 146), polar(angle + 180, 146)], "#2d4a4d")
    for offset in range(-80, 81, 20):
        x = 66 + abs(offset) * 0.2
        line([(20, cy + offset), (x, cy + offset)], "#658586", 1)
        line([(x - 5, cy + offset - 3), (x, cy + offset), (x - 5, cy + offset + 3)], "#658586", 1)
    r = 137
    coords = [(cx + r * x, cy - r * y) for x, y in trial["outline"]]
    d.polygon([P(q) for q in coords], fill="#523f33")
    line(coords + coords[:1], warm, 2.5)
    dot(cx, cy, 0.8 * r, "#194341", good, 2.4)
    line(coords + coords[:1], warm, 2)
    for a in trial["first_angles"]:
        dot(*polar(a, 156), 4.5, white)
        text(*polar(a, 181), str(a) + "°", 15, white, "mono", "mm")
    line([polar(fine, 136), polar(fine, 178)], gold, 1.7)
    dot(*polar(fine, 156), 7, sea, gold, 2)
    dot(*polar(fine, 156), 2.5, gold)
    text(402, 312, "5", 17, gold, "bold", "rm")
    line([(24, 431), (417, 431)], "#405c5f", 1)
    line([(26, 461), (48, 461)], good, 3)
    text(57, 461, "Disk", 16, white)
    line([(122, 461), (144, 461)], warm, 3)
    text(153, 461, "Rival", 16, white)
    text(415, 461, "+7.448% area or more", 14, "#e9dccc", "body", "rm")
    text(475, 46, "Four identical readings.", 36, ink, "serif")
    text(475, 90, "Where should the fifth go?", 36, ink, "serif")
    text(476, 143, "With error ±0.026945, every whole degree can fail.", 19, gray)
    text(476, 173, "A small turn separates these two walls.", 19, gray)
    text(476, 217, "GAP ABOVE TWICE THE ERROR", 13, ink, "bold")
    text(1062, 217, "millionths", 14, gray, "body", "rm")
    left, right, base, unit = 520, 1063, 271, 51
    lo, hi = 337.54, 338.025

    def position(u):
        return left + (u - lo) / (hi - lo) * (right - left), base - unit * margin(u)

    for v in (0, -1, -2, -3):
        y = base - unit * v
        text(left - 12, y, str(v), 14, gray, "mono", "rm")
        line([(left, y), (right, y)], ink if v == 0 else "#d1dbd7", 1)
    curve = [position(lo + (hi - lo) * j / 400) for j in range(401)]
    for p, q in zip(curve, curve[1:]):
        line([p, q], teal if p[1] <= base else copper, 2.5)
    assert 0.29 < margin(fine) < 0.5 and -2.7 < margin(338) < -2.4
    for a, v, word, color in (
        (fine, "337.78125°", "Separates", teal),
        (338, "338°", "Ambiguous", copper),
    ):
        x, y = position(a)
        line([(x, y), (x, 440)], color, 1)
        dot(x, y, 5, color, white)
        if color == teal:
            text(x + 17, y - 12, word, 16, color, "bold")
            text(x, 463, v, 16, color, "mono", "mm")
        else:
            text(x - 18, y + 7, word, 16, color, "bold", "rm")
            text(x + 12, 463, v, 16, color, "mono", "rm")
    text(left, 463, "337.54°", 14, gray, "mono")
    dest = BASE / "docs/fifth-receiver.png"
    pic.resize((width * 3 // 2, height * 3 // 2), Image.Resampling.LANCZOS).save(dest)
    print("Wrote", dest.name, dest.stat().st_size, "bytes")


if __name__ == "__main__":
    draw()
