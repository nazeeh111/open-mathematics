"""Vector illustrations and plots from archived values. Requires ReportLab and Pillow."""

import json
from math import log10, sqrt
from pathlib import Path

from PIL import Image
from reportlab.lib.colors import HexColor
from reportlab.lib.utils import ImageReader
from reportlab.pdfgen import canvas

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT / "paper" / "art"
ART.mkdir(exist_ok=True)
ink = "#193234"
green = "#037360"
copper = "#a94b13"
gray = "#526364"
pale = "#eef3f2"
line = "#cbd8d5"
writer = None


def start(name, height):
    global writer
    writer = canvas.Canvas(str(ART / (name + ".pdf")), pagesize=(448, height), invariant=True)
    writer.setTitle(name)
    writer.setAuthor("Inverse Physics")
    writer.setLineJoin(1)
    writer.setLineCap(1)


def text(x, y, s, size=9, color=ink, align="left", bold=False, font=None):
    writer.setFont(font or ("Helvetica-Bold" if bold else "Helvetica"), size)
    writer.setFillColor(HexColor(color))
    {"left": writer.drawString, "right": writer.drawRightString, "mid": writer.drawCentredString}[
        align
    ](x, y, s)


def stroke(points, color=ink, width=1, dash=None):
    p = writer.beginPath()
    p.moveTo(*points[0])
    for xy in points[1:]:
        p.lineTo(*xy)
    writer.setStrokeColor(HexColor(color))
    writer.setLineWidth(width)
    writer.setDash(dash or [])
    writer.drawPath(p)
    writer.setDash([])


def dot(x, y, r, fill, edge=None, width=1):
    writer.setFillColor(HexColor(fill))
    writer.setLineWidth(width)
    if edge:
        writer.setStrokeColor(HexColor(edge))
    writer.circle(x, y, r, fill=1, stroke=int(edge is not None))


def block(x, y, w, h, fill):
    writer.setFillColor(HexColor(fill))
    writer.rect(x, y, w, h, fill=1, stroke=0)


def rates():
    start("resolution", 222)
    data = json.loads((ROOT / "benchmarks/rates.json").read_text())
    values = data["curve"]
    a, p = data["curve_a"], data["curve_p"]
    hmin, hmax = values[0][0], values[-1][0]
    hstar = (sqrt(3) * p / 8) ** 0.25 * sqrt(a)

    def x(h):
        return 52 + 381 * log10(h / hmin) / log10(hmax / hmin)

    def y(g):
        return 40 + 149 * (log10(g) + 8.55) / 2.55

    text(4, 208, "Full power gap", 10, ink, bold=True)
    text(443, 208, "Radius 0.0016    |    Conductivity 3", 8.5, gray, "right")
    for val, s in [(1e-6, "1e-6"), (1e-7, "1e-7"), (1e-8, "1e-8"), (3e-9, "3e-9")]:
        line_y = y(val)
        stroke([(52, line_y), (433, line_y)], line, 0.55)
        text(45, line_y - 3, s, 8, gray, "right")
    for h in [0.002, 0.004, 0.008, 0.016, 0.032, 0.06]:
        text(x(h), 26, str(h), 8, gray, "mid")
        stroke([(x(h), 40), (x(h), 189)], line, 0.42)
    text(242, 5, "Half-spacing in tank radii", 9, ink, "mid")
    stroke([(x(hstar), 40), (x(hstar), 189)], gray, 0.85, [1, 3])
    text(x(hstar) + 6, 178, "Predicted minimum", 8, ink)
    text(x(hstar) + 6, 166, f"h = {hstar:.5f}", 8, gray)
    stroke([(x(h), y(g)) for h, g, l in values], green, 2.2)
    stroke([(x(h), y(l)) for h, g, l in values], copper, 1.15, [3, 3])
    for h, g, l in values[::4]:
        dot(x(h), y(g), 2.25, "#ffffff", green, 1.2)
    j = min(values, key=lambda r: r[1])
    dot(x(j[0]), y(j[1]), 3.2, green)
    stroke([(149, 177), (167, 177)], green, 2.2)
    text(173, 174, "Numerical norm", 8.5)
    stroke([(149, 163), (167, 163)], copper, 1.3, [3, 3])
    text(173, 160, "Leading expression", 8.5)
    text(72, 53, "Interaction dominates", 8, gray)
    writer.save()


def waves():
    start("wave", 157)
    for i, (header, secondary) in enumerate(
        [
            ("An exposed meeting", "Test the normal derivative"),
            ("A larger rival", "Follow one nonzero ray"),
            ("A smaller rival", "Count invariant modes"),
        ]
    ):
        x = 75 + 149 * i
        text(x, 143, header, 9.6, ink, "mid", True)
        text(x, 7, secondary, 8.1, gray, "mid")
        dot(x, 78, 35, "#e2f0ed", green, 1.3)
        if i == 0:
            dot(x + 19, 78, 35, "#fdf3e9", copper, 1.2)
            writer.setStrokeColor(HexColor(green))
            writer.setLineWidth(1.5)
            writer.circle(x, 78, 35, fill=0, stroke=1)
            yy = 78 + sqrt(35**2 - 9.5**2)
            dot(x + 9.5, yy, 2.4, ink)
            for sign, color in [(1, green), (-1, copper)]:
                stroke([(x + 9.5, yy), (x + 9.5 + sign * 5, yy + 17)], color, 1.2)
            dot(x + 9.5, 156 - yy, 2.4, ink)
        if i == 1:
            writer.setStrokeColor(HexColor(copper))
            writer.setLineWidth(1.3)
            writer.setDash([4, 2])
            writer.ellipse(x - 54, 31, x + 58, 124, stroke=1, fill=0)
            writer.setDash([])
            stroke([(x - 35, 78), (x - 70, 78)], ink, 1.4)
            stroke([(x - 64, 74), (x - 70, 78), (x - 64, 82)], ink, 1.4)
            dot(x - 54, 78, 2.5, copper)
            text(x, 75, "5 / k", 9, green, "mid")
        if i == 2:
            dot(x + 5, 78, 18, "#fdf3e9", copper, 1.4)
            text(x - 17, 99, "V", 9, green, "mid")
            text(x + 5, 75, "D", 9, copper, "mid")
    writer.save()


def maps():
    start("water", 285)
    data = json.loads((ROOT / "work" / "tank_visual.json").read_text())
    bench = json.loads((ROOT / "benchmarks" / "tank.json").read_text())
    for i, (v, q) in enumerate(zip(data, bench["phantoms"])):
        x = 14 + i * 110
        text(x + 45, 273, "Phantom " + str(i + 1), 9, ink, "mid", True)
        for j, key in enumerate(("active", "truth")):
            values = v[key]
            cap = sorted(map(abs, values))[round(len(values) * 0.98)] if j == 0 else 1
            img = Image.new("RGB", (80, 80))
            colors = []
            for k, z in enumerate(values):
                z = z / cap if j == 0 else {0: 0, 1: -1, 2: 1}[z]
                s = min(abs(z), 1)
                col = (5, 120, 102) if z > 0 else (202, 94, 24)
                neutral = (235, 242, 241)
                colors.append(tuple(round(t + (u - t) * s) for t, u in zip(neutral, col)))
            img.putdata(colors)
            y = 177 - j * 111
            writer.saveState()
            path = writer.beginPath()
            path.circle(x + 45, y + 45, 45)
            writer.clipPath(path, stroke=0)
            writer.drawImage(ImageReader(img), x, y, 90, 90)
            writer.restoreState()
            writer.setStrokeColor(HexColor("#acbdb9"))
            writer.setLineWidth(0.7)
            writer.circle(x + 45, y + 45, 45, fill=0, stroke=1)
            text(x + 45, y - 11, "Estimate" if j == 0 else "Reference", 8, gray, "mid")
        text(
            x + 45,
            34,
            f"{100 * q['active12']['relative_difference_error']:.1f}% error",
            9,
            ink,
            "mid",
            True,
        )
    block(62, 8, 8, 8, "#ca5e18")
    text(76, 8, "Resistive", 8.5)
    block(172, 8, 8, 8, "#057866")
    text(186, 8, "Conductive", 8.5)
    block(282, 8, 8, 8, "#ebf2f1")
    text(296, 8, "Water background", 8.5)
    writer.save()


def principle():
    start("decisions", 140)
    text(4, 127, "Prediction intervals", 9.5, ink, bold=True)
    text(445, 127, "Power loss relative to the single disk, in units of 10^-9", 8, gray, "right")
    data = json.loads((ROOT / "benchmarks" / "finite.json").read_text())["continuum_certificate"]

    def x(v):
        return 91 + (v + 68) * 1.22

    for t in [-60, 0, 60, 120, 180]:
        stroke([(x(t), 16), (x(t), 117)], line, 0.65)
        text(x(t), 4, str(t), 8, gray, "mid")
    for j, tag in enumerate(["dipole", "quadrupole", "mixed"]):
        a = data[tag]
        center = (a["two_mid"] - a["one"]) * 1e9
        radius = 60 + a["two_error"] * 1e9
        y = 104 - 35 * j
        text(4, y - 5, tag.title(), 9, ink)
        for offset, mu, err, col in [(6, 0, 60, copper), (-6, center, radius, green)]:
            stroke([(x(mu - err), y + offset), (x(mu + err), y + offset)], col, 4)
            dot(x(mu), y + offset, 2.6, "#ffffff", col)
        if j == 2:
            text(x(71.4), y - 2, "gap", 7.5, gray, "mid")
    writer.save()


def explore():
    from math import cos, pi, sin

    start("explore", 211)
    record = json.loads((ROOT / "benchmarks/flow.json").read_text())["withheld"]
    paths = record["paths"]

    def pt(r, t):
        return center + scale * r * cos(t), 104 + scale * r * sin(t)

    def outline(vals, col, weight=1, dash=None):
        seq = [pt(r, 2 * pi * i / len(vals)) for i, r in enumerate(vals)]
        stroke(seq + [seq[0]], col, weight, dash)

    for i, caption in enumerate(["Backward transport", "Single-wave reconstruction"]):
        center, scale = 111 + 224 * i, 48.0
        text(center, 199, caption, 10, ink, "mid", True)
        dot(center, 104, scale * 1.8, "#f6f9f9", line, 0.7)
        for j in range(8):
            stroke([(center, 104), pt(1.8, pi * j / 4)], line, 0.5)
        if i == 0:
            for j in range(0, len(paths[0][0]), 2):
                points = [pt(row[0][j], row[1][j]) for row in paths]
                stroke(points, green, 0.46)
                dot(*points[-1], 0.85, copper)
        else:
            for idx, col in [(12, copper), (2, green)]:
                item = record["experiments"][idx]
                assert item["order"] == 16
                outline(item["estimate"], col, 1.5)
        outline(record["truth"], ink, 0.8, [2, 2])
    text(111, 4, "64 paths shown from 256 launches", 8, gray, "mid")
    text(335, 4, "192 receivers, 33 retained modes", 8, gray, "mid")
    writer.save()


def probe():
    from math import cos, pi, sin

    start("probe", 206)
    data = json.loads((ROOT / "benchmarks/probe.json").read_text())["plane"]
    rows = data["placements"]
    best = data["best"]
    degree = data["angle_step_degrees"]
    alpha = best["index"] * degree
    colors = [green, copper]
    text(4, 192, "One probe, two rival walls", 10, ink, bold=True)
    text(203, 192, "Backscatter intensity", 10, ink, bold=True)
    text(444, 192, "120 placements", 8.2, gray, "right")
    cx, cy, scale = 87, 104, 42
    rad = scale * data["point_radius"]
    dot(cx, cy, rad, "#f8faf9", line, 0.8)
    for y in range(-2, 3):
        stroke([(4, cy + 13 * y), (41, cy + 13 * y)], gray, 0.68)
        stroke([(38, cy + 13 * y + 2), (41, cy + 13 * y), (38, cy + 13 * y - 2)], gray, 0.68)
    for i, (x, y) in enumerate(data["centers"]):
        xp, yp = cx + scale * x, cy + scale * y
        dot(xp, yp, scale * data["disk_radius"], ["#e2f0ed", "#fdf3e9"][i], colors[i], 1.4)
        text(xp, yp - 3, "AB"[i], 9.5, colors[i], "mid", True)

    def position(t):
        return cx + rad * cos(pi * t / 180), cy + rad * sin(pi * t / 180)

    for row in rows:
        dot(*position(degree * row["index"]), 0.85, "#829897")
    px, py = position(alpha)
    dot(px, py, scale * data["probe_radius"], ink)
    stroke([(px, py - 6.5), (px, py - 15), (px + 9, py - 15)], ink, 0.65)
    text(px + 13, py - 18, f"{alpha} degrees", 8.3, ink)

    def x(t):
        return 211 + 218 * t / 360

    def y(z):
        return 38 + 132 * (z - 0.16) / 0.17

    for t in [0, 90, 180, 270, 360]:
        text(x(t), 23, str(t), 8, gray, "mid")
    for z in [0.18, 0.22, 0.26, 0.30]:
        stroke([(211, y(z)), (429, y(z))], line, 0.6)
        text(204, y(z) - 3, format(z, ".2f"), 8, gray, "right")
    stroke(
        [(211, y(data["local"][0]["baseline"])), (429, y(data["local"][0]["baseline"]))],
        gray,
        0.6,
        [3, 3],
    )
    stroke([(x(alpha), 38), (x(alpha), 170)], gray, 0.7, [1, 2])
    for i, col in enumerate(colors):
        seq = [(x(row["index"] * degree), y(row["readings"][i])) for row in rows]
        seq.append((x(360), seq[0][1]))
        stroke(seq, col, 1.5)
        dot(x(alpha), y(best["readings"][i]), 2.9, "#ffffff", col, 1.65)
    text(320, 6, "Probe angle in degrees", 8.5, ink, "mid")
    text(4, 6, "Dashes show the unprobed reading.", 8, gray)
    writer.save()


def strip():
    from math import cos, pi, sin

    start("strip", 248)
    data = json.loads((ROOT / "benchmarks/strip.json").read_text())
    row = next(r for r in data["checks"] if r["n"] == 8 and r["split"] == 4)
    text(4, 234, "Strip position", 10, ink, bold=True)
    text(108, 234, "Scalar power", 10, ink, bold=True)
    text(260, 234, "Effective conductances", 10, ink, bold=True)
    powers = row["powers"]
    low, high = min(powers), max(powers)

    def x(v):
        return 111 + 98 * (v - low) / (high - low)

    for v in [low, high]:
        text(x(v), 211, format(v, ".3f"), 8, gray, "mid")
        stroke([(x(v), 14), (x(v), 206)], line, 0.6)
    for j in range(8):
        text(22 + 9 * j, 211, str(j + 1), 8, gray, "mid")
    for i, (m, v) in enumerate(zip(row["masks"], powers, strict=True)):
        y = 202 - 6.75 * i
        if i in (0, 6, 13, 20, 27):
            text(13, y - 2.5, str(i + 1), 7.4, gray, "right")
        for j in range(8):
            active = m and m[0] <= j < m[1]
            block(18.3 + 9 * j, y - 2.7, 7.4, 5.4, (green if j < 4 else copper) if active else pale)
        stroke([(111, y), (x(v), y)], "#b2c0bd", 1.4)
        dot(x(v), y, 1.95, ink)
    stroke([(232, 16), (232, 218)], line, 0.7)

    def node(i):
        angle = pi * (1.375 - 0.25 * i)
        return 341 + 77 * cos(angle), 126 + 77 * sin(angle)

    values = sorted((-row["recovered"][i][j], i, j) for j in range(8) for i in range(j))
    top = values[-1][0]
    for w, i, j in values:
        stroke(
            [node(i), node(j)], "#859795" if w < 0.70 * top else "#395451", 0.28 + 3.25 * w / top
        )
    for i in range(8):
        x0, y0 = node(i)
        dot(x0, y0, 9.7, green if i < 4 else copper, "#ffffff", 1.0)
        text(x0, y0 - 3.0, str(i + 1), 9, "#ffffff", "mid", True)
    text(341, 23, "Wider edges conduct more.", 8.4, gray, "mid")
    text(341, 10, "Colors identify the two terminals.", 8.4, gray, "mid")
    writer.save()


def shape():
    start("shape", 333)
    results = json.loads((ROOT / "benchmarks/shape.json").read_text())
    for i, (name, title) in enumerate([("pear", "Pear"), ("cove", "Cove"), ("six", "Six lobes")]):
        x = 99 + 139 * i
        rows = results[name]["series"]
        text(x, 320, title, 10, ink, "mid", True)
        stroke([(x - 55, 282), (x + 55, 282)], line, 0.65)
        from math import pi, sin

        v = rows[-1]["voltages"]
        path = [
            (x - 55 + 110 * j / len(v), 282 + 107 * (a + sin(2 * pi * j / len(v))))
            for j, a in enumerate(v)
        ]
        stroke(path + [(x + 55, path[0][1])], green, 1.5)
        for j, p in enumerate(path[::16]):
            dot(*p, 2, "#ffffff", green, 1.0)
        for key, col, thick, dash in [
            ("truth", ink, 1.95, None),
            ("estimate", copper, 1.15, [3, 2]),
        ]:
            out = [(x + 53 * a, 178 + 53 * b) for a, b in rows[0][key]]
            stroke(out + [out[0]], col, thick, dash)

        def level(error):
            return 34 + 7.8 * (log10(error) + 10)

        for g in [1.0e-2, 1.0e-5, 1.0e-8]:
            stroke([(x - 54, level(g)), (x + 54, level(g))], line, 0.65)
            if i == 0:
                text(40, level(g) - 2.7, format(g, ".0e"), 7.5, gray, "right")
        points = []
        for j, row in enumerate(rows):
            xt = x - 52 + 26 * j
            text(xt, 24, str(row["count"]), 7.4, gray, "mid")
            points.append((xt, level(row["mean_error"])))
        stroke(points, green, 1.35)
        for p in points:
            dot(*p, 2.1, "#ffffff", green, 1.25)
    text(5, 304, "Voltage", 7.7, gray)
    text(5, 293, "change", 7.7, gray)
    text(5, 186, "Wall", 7.7, gray)
    text(5, 175, "at 12", 7.7, gray)
    text(5, 164, "points", 7.7, gray)
    text(5, 112, "Error", 7.7, gray)
    stroke([(59, 8), (79, 8)], ink, 1.85)
    text(85, 5, "Reference", 8, ink)
    stroke([(157, 8), (177, 8)], copper, 1.25, [3, 2])
    text(183, 5, "Estimate", 8, ink)
    text(431, 5, "Readings per circumference", 8, gray, "right")
    writer.save()


def mask():
    from math import cos, pi, sin

    start("mask", 197)
    rec = json.loads((ROOT / "benchmarks/masks.json").read_text())
    text(4, 183, "Same disk reference", 9.7, ink, bold=True)
    text(195, 183, "Gap in measured power", 9.7, ink, bold=True)

    def curve(n, x, y):
        r = rec["reference_radius"]
        dot(x, y, 32 * r, "#f4f7f7", ink, 0.9)
        outline = []
        for j in range(2048):
            t = j * 2 * pi / 2048
            z = complex(cos(t), sin(t))
            u = sum(
                c * z ** (k * n + 1) / (k * n + 1)
                for k, c in enumerate([1, 0.6, 0.13, 0.012, 0.0004])
            )
            outline.append((x + 32 * u.real, y + 32 * u.imag))
        stroke(outline + [outline[0]], green, 1.6)

    curve(4, 43, 102)
    curve(32, 125, 102)
    text(43, 50, "N = 4", 8.5, ink, "mid")
    text(125, 50, "N = 32", 8.5, ink, "mid")
    text(84, 29, "Green shows the rippled wall.", 8, gray, "mid")
    text(84, 17, "The scale is shared.", 8, gray, "mid")
    rows = rec["sequence"]

    def pt(j, val):
        return (216 + 211 * j / (len(rows) - 1), 39 + 24 * (log10(val) + 6))

    for t in [-6, -5, -4, -3, -2, -1]:
        y = pt(0, 10**t)[1]
        stroke([(216, y), (427, y)], line, 0.55)
        text(209, y - 2.5, "1e" + str(t), 8, gray, "right")
    for j in [0, 3, 6, 9, 13]:
        text(pt(j, 1)[0], 24, str(rows[j]["n"]), 8, gray, "mid")
    stroke([pt(0, 0.002), pt(13, 0.002)], gray, 0.85, [2, 2])
    text(424, pt(0, 0.002)[1] - 10, "Twice the error", 7.8, gray, "right")
    for k, col in [(1, copper), (2, green)]:
        points = [pt(j, r["gaps"][k]) for j, r in enumerate(rows)]
        stroke(points, col, 1.6)
        for p in points:
            dot(*p, 1.8, "#fffFFF", col, 1.1)
    text(323, 5, "Number of ripples", 8.5, gray, "mid")
    text(426, 158, "Double step", 8, green, "right", True)
    text(379, 53, "First step", 8, copper, "right", True)
    writer.save()


def acoustic():
    from math import cos, pi, sin

    start("acoustic", 211)
    ref = json.loads((ROOT / "benchmarks/ellipses.json").read_text())
    field = json.loads((ROOT / "work/preview.json").read_text())
    n = field["n"]
    text(4, 198, "The simulated pressure", 9.6, ink, bold=True)
    text(207, 198, "The 12 readings and the fitted response", 9.6, ink, bold=True)
    arr = Image.new("RGB", (n, n))
    pix = []
    for u in field["real"]:
        v = u / field["gain"]
        q = min(1, abs(v) / 1.5)
        a = (18, 41, 46)
        b = (79, 192, 164) if v >= 0 else (220, 109, 46)
        pix.append(tuple(int(i + (j - i) * q) for i, j in zip(a, b)))
    arr.putdata(pix)
    writer.drawImage(ImageReader(arr), 5, 20, 169, 169)

    def at(x, y):
        return 89.5 + 84.5 * x / field["extent"], 104.5 + 84.5 * y / field["extent"]

    x, y, m, l, psi = ref["ellipses"][0]["truth"]
    curve = []
    for i in range(251):
        t = 2 * pi * i / 250
        u = m * cos(t)
        v = l * sin(t)
        curve.append(at(x + u * cos(psi) - v * sin(psi), y + u * sin(psi) + v * cos(psi)))
    stroke(curve, "#ffffff", 1.15)
    focus = sqrt(m * m - l * l)
    ps = [at(x + sgn * focus * cos(psi), y + sgn * focus * sin(psi)) for sgn in [-1, 1]]
    stroke(ps, "#ffd78e", 0.6)
    for p in ps:
        dot(*p, 1.55, "#ffd78e")
    for j in field["training"]:
        t = j * pi / 96
        dot(*at(3.32 * cos(t), 3.32 * sin(t)), 1.85, "#ffffff", ink, 0.55)
    text(89.5, 5, "Dots mark the fitted directions.", 8, gray, "mid")

    def point(u, v):
        return 214 + 216 * u / 192, 100 + 28 * v

    for q in [-1, 0, 1, 2]:
        y = point(0, q)[1]
        stroke([(214, y), (430, y)], line, 0.6)
        text(206, y - 3, str(q), 7.8, gray, "right")
    for j in (0, 48, 96, 144, 192):
        x = point(j, 0)[0]
        text(x, 27, str(int(j * 360 / 192)), 8, gray, "mid")
    for idx, (color, tag) in enumerate([(green, "Real"), (copper, "Imaginary")]):
        values = field["prediction"][0]
        stroke([point(i, values[i % 192][idx]) for i in range(193)], color, 1.35)
        for j in field["training"]:
            dot(*point(j, ref["first_samples"][j][idx]), 2.1, "#ffffff", color, 1.15)
        x = 246 + idx * 80
        stroke([(x, 180), (x + 16, 180)], color, 1.5)
        text(x + 20, 177.5, tag, 8, ink)
    text(322, 5, "Receiver angle in degrees", 8, gray, "mid")
    writer.save()


def pressure_paths():
    import numpy as np

    start("pressure-paths", 224)
    d = json.loads((ROOT / "work/buffered-views.json").read_text())
    n = d["size"]
    text(4, 211, "A narrow break lets the search cross the wall", 10.6, ink, bold=True)
    for i, (name, m, tag) in enumerate(
        [
            ("02", "initial", "Initial rule"),
            ("02", "revised", "Revised rule"),
            ("pair", "revised", "Two disks, revised rule"),
        ]
    ):
        obj = d["cases"][name]
        maps = obj["frames"][0]
        row = obj["score"][0][m]

        def recover(code):
            arr = np.zeros(n * n, dtype=bool)
            for a, b in zip(code[::2], code[1::2], strict=True):
                arr[a:b] = True
            return arr.reshape((n, n))

        truth = recover(maps["truth"])
        found = recover(maps[m]["estimate"])
        reach = recover(maps[m]["reached"])
        boundary = truth & (
            ~np.roll(truth, 1, 0)
            | ~np.roll(truth, -1, 0)
            | ~np.roll(truth, 1, 1)
            | ~np.roll(truth, -1, 1)
        )
        boundary = boundary | np.roll(boundary, 1, 0) | np.roll(boundary, 1, 1)
        a = np.zeros((n, n, 3), dtype=np.uint8)
        a[:] = [229, 234, 231]
        a[found] = [4, 114, 100]
        a[truth & reach] = [223, 132, 68]
        a[boundary] = [15, 31, 32]
        x = 4 + 149 * i
        text(x, 188, tag, 9.0, ink, bold=True)
        writer.drawImage(ImageReader(Image.fromarray(a)), x, 42, 139, 139)
        text(x, 27, "Overlap %.1f%%" % (100 * row["overlap"]), 8.6, ink)
    for x, c, t in [
        (4, green, "Reconstruction"),
        (132, "#df8444", "False passage"),
        (265, ink, "Reference outline"),
    ]:
        block(x, 3.5, 7, 7, c)
        text(x + 12, 4, t, 8, gray)
    writer.save()


def two_drives():
    from math import cos, pi, sin

    start("crossed", 201)
    d = json.loads((ROOT / "benchmarks/crossed.json").read_text())
    data = d["grids"][-1]["records"]
    text(3, 188, "One change, two signals", 10.1, ink, bold=True)
    text(185, 188, "Measured power drop", 10.1, ink, bold=True)
    cx, cy, r = 76, 110, 53
    dot(cx, cy, r, "#dee9e5", ink, 0.6)
    for sg in (-1, 1):
        path = writer.beginPath()
        path.moveTo(cx, cy)
        for v in range(-45, 46):
            path.lineTo(cx + sg * r * cos(v * pi / 180), cy + sg * r * sin(v * pi / 180))
        path.close()
        writer.setFillColor(HexColor("#b9d5ce"))
        writer.drawPath(path, stroke=0, fill=1)
    for i in range(4):
        q = i * pi / 2
        arc = [
            (cx + (r + 1) * cos(q + v * pi / 320), cy + (r + 1) * sin(q + v * pi / 320))
            for v in range(-20, 21)
        ]
        stroke(arc, copper if i % 2 else green, 4.8)
    dot(cx, cy, r / 4, "#ffffff", ink, 1)
    text(cx, cy - 2, "s", 8.5, ink, "mid", True)
    text(cx + 31, cy - 3, "2", 10, ink, "mid")
    text(cx, cy + 28, "0.5", 10, ink, "mid")
    text(cx + 64, cy - 3, "A", 9.5, green, "mid", True)
    text(cx, cy + 61, "B", 9.5, copper, "mid", True)
    text(cx, 33, "Central disk at s = 1/4", 8.4, gray, "mid")
    text(cx, 18, "Conductivity multiplied by 1.5", 8.1, gray, "mid")

    def point(j, h):
        return 220 + 52 * j, 38 + (5.5 + log10(h)) * 28.4

    for i in range(1, 6):
        y = point(0, 10.0 ** (-i))[1]
        text(211, y - 3, "0." + "0" * (i - 1) + "1", 7.7, gray, "right")
        stroke([(218, y), (430, y)], line, 0.62)
    for axis, color in enumerate([green, copper]):
        pts = [point(j, item["powers"][axis]["change"]) for j, item in enumerate(data)]
        stroke(pts, color, 1.6)
        for x, y in pts:
            dot(x, y, 2.35, "#ffffff", color, 1.35)
        text(440, y - 3, "AB"[axis], 9, color, "mid", True)
    for j in range(5):
        text(point(j, 1)[0], 24, "1/" + str(2 ** (2 + j)), 8, gray, "mid")
    text(320, 5, "Radius of changed disk", 8.5, gray, "mid")
    writer.save()


def one_sided():
    start("displaced", 199)
    for center, n, x, c, L in [(111, 2, 9 / 8, 17 / 8, 61 / 16), (337, 3, 15 / 8, 1, 71 / 16)]:
        scale = 73 / L
        y = 96
        base = center - scale * c
        text(center, 186, ("Plane" if n == 2 else "Space") + "   /   k = 1", 10, ink, "mid", True)
        dot(center, y, 73, "#f1f6f4", green, 1.2)
        stroke([(center - 100, y), (center + 91, y)], gray, 0.65, [2, 3])
        dot(base, y, x * scale, "#f9e9d9", copper, 1)
        dot(base, y, 1.85, copper)
        dot(center, y, 1.85, green)
        stroke([(center - 102, y + 32), (center - 78, y + 32)], ink, 1)
        stroke([(center - 83, y + 35), (center - 78, y + 32), (center - 83, y + 29)], ink, 1)
        text(center - 91, y + 39, "p", 9, ink, "mid", True)
        stroke([(center, y), (center + 43.8, y + 58.4)], green, 0.85)
        text(center + 22, y + 41, "61/16" if n == 2 else "71/16", 9, green, "right", True)
        stroke([(base, y), (base - 0.6 * x * scale, y - 0.8 * x * scale)], copper, 0.85)
        text(base + 4, y - 14, "9/8" if n == 2 else "15/8", 9, copper, "mid", True)
        text(center, 5, "Forward shift   17/8" if n == 2 else "Forward shift   1", 9, gray, "mid")
    writer.save()


def heat_budget():
    start("heat-budget", 185)
    data = json.loads((ROOT / "benchmarks/thermal.json").read_text())
    vals = [128 * row["flux"][14] for row in data["centered"]["data"]]
    text(8, 170, "One probe through slot 8", 11, ink, bold=True)
    text(8, 155, "Predicted flux / h   ·   error allowance 1/8", 8.6, gray)

    def x(z):
        return 18 + z * 117

    for i in range(5):
        stroke([(x(i / 2), 31), (x(i / 2), 135)], line, 0.55)
        text(x(i / 2), 19, str(i / 2).removesuffix(".0"), 8.4, gray, "mid")
    for y, label, p, color in [
        (122, "Left", 0.5, copper),
        (83, "Slot 8", 1, green),
        (44, "Right", 1.5, copper),
    ]:
        stroke([(x(p - 0.125 - 4 / 128), y), (x(p + 0.125), y)], color, 6.5)
        text(x(p + 0.125) + 9, y, label, 8.7, color, bold=True)
    for j, val in enumerate(vals, 1):
        y = 122 if j < 8 else 44 if j > 8 else 83
        dot(x(val), y + (j - 4 if j < 8 else j - 12 if j > 8 else 0) * 3.9, 1.55, ink)
    stroke([(267, 10), (267, 174)], line, 1)
    text(284, 170, "Readings to locate one slot", 11, ink, bold=True)
    text(284, 155, "Worst case   ·   15 positions", 8.6, gray)
    for i, label in enumerate(("Error / h", "Adaptive", "Fixed")):
        text([284, 379, 438][i], 128, label, 8.5, gray, "right" if i else "left", True)
    stroke([(284, 119), (440, 119)], ink, 0.8)
    for i, row in enumerate([("1/8", "3", "7"), ("1/3", "4", "14"), ("1/2", "No guarantee", "")]):
        for j, txt in enumerate(row):
            text(
                [284, 379 if i < 2 else 438, 438][j],
                105 - i * 22,
                txt,
                9.2,
                green if j == 1 and i < 2 else ink,
                "right" if j else "left",
                j == 1,
            )
    stroke([(284, 50), (440, 50)], line, 0.8)
    text(284, 36, "With unknown profiles, 4 adaptive", 8.45, gray)
    text(284, 24, "or 14 fixed readings suffice at both", 8.45, gray)
    text(284, 12, "of the lower noise levels.", 8.45, gray)
    writer.save()


def twin_directions():
    from math import cos, hypot, pi, sin

    start("twin-directions", 211)
    data = json.loads((ROOT / "benchmarks/twins.json").read_text())
    text(6, 195, "Which wall made the wave?", 11, ink, bold=True)
    text(207, 195, "Distance between the complex predictions", 10.8, ink, bold=True)
    cx, cy, scale = 89, 105, 58
    stroke([(cx - 78, cy), (cx + 78, cy)], line, 0.55)
    stroke([(cx, cy - 76), (cx, cy + 76)], line, 0.55)

    def pos(x, y):
        return cx + scale * x, cy + scale * y

    def radial(i, r):
        return pos(r * cos(i * pi / 180), r * sin(i * pi / 180))

    for i in range(0, 360, 5):
        stroke([radial(i, 1.25), radial(i, 1.30 if i % 30 == 0 else 1.27)], gray, 0.6)
    path = data["outline"] + [data["outline"][0]]
    stroke([pos(x, y) for x, y in path], copper, 1.9)
    stroke([radial(i, 0.8) for i in range(361)], green, 1.5)
    for i in data["first_angles"]:
        dot(*radial(i, 1.29), 2.6, ink)
    stroke([radial(338, 1.04), radial(338, 1.40)], ink, 0.7)
    dot(*radial(338, 1.29), 4.2, "#f7cd80", ink, 1.0)
    text(176, 58, "338°", 8.3, ink, "mid", True)
    for i in (-9, 0, 9):
        stroke([(6, cy + i), (26, cy + i)], gray, 1)
        stroke([(23, cy + i + 2), (26, cy + i), (23, cy + i - 2)], gray, 1)
    text(10, cy - 20, "p", 8.4, gray, "mid")
    stroke([(17, 9), (31, 9)], green, 1.8)
    text(36, 6, "Disk", 8.6, ink)
    stroke([(83, 9), (97, 9)], copper, 1.8)
    text(102, 6, "Second wall", 8.6, ink)

    def x(i):
        return 227 + 209 * i / 360

    def y(v):
        return 48 + 2020 * v

    gap = [hypot(a - b, c - d) for (a, c), (b, d) in zip(data["disk"], data["rival"], strict=True)]
    for tick in (0, 0.02, 0.04, 0.06):
        stroke([(x(0), y(tick)), (x(360), y(tick))], line, 0.6)
        text(x(0) - 6, y(tick) - 3, format(tick, ".2f"), 8, gray, "right")
    for i in (0, 90, 180, 270, 360):
        text(x(i), 20, str(i) + "°", 8.2, gray, "mid")
    stroke([(x(i), y(a)) for i, a in enumerate(gap + [gap[0]])], green, 1.6)
    for i in data["first_angles"]:
        dot(x(i), y(gap[i]), 2.7, ink)
        text(x(i), y(0) - 13, str(i) + "°", 7.8, ink, "mid", True)
    i = data["selected"]
    dot(x(i), y(gap[i]), 3.8, "#f7cd80", ink, 1.0)
    stroke([(x(i) - 5, y(gap[i])), (x(i) - 39, y(gap[i]))], ink, 0.65)
    text(x(i) - 43, y(gap[i]) - 3, "Fifth reading", 8.6, ink, "right", True)
    text((x(0) + x(360)) / 2, 6, "Receiver direction", 8.6, gray, "mid")
    writer.save()


def mapped_walls():
    from math import cos, pi, sin

    start("mapped-walls", 180)
    text(5, 165, "One parameter circle, many possible walls", 11, ink, bold=True)
    for x, coeff, cap in [
        (73, [0.33, 0.17], "Two negative powers"),
        (224, [0.07, 0.02, 0.174j], "Three negative powers"),
        (375, [0.1j, 0.035, 0.02, 0.014j, 0.092], "Five negative powers"),
    ]:

        def z(phi, coeff=coeff):
            return complex(cos(phi), sin(phi)) + sum(
                c * complex(cos(j * phi), -sin(j * phi)) for j, c in enumerate(coeff, 1)
            )

        def pt(i, x=x, z=z):
            w = z(2 * pi * i / 432)
            return x + 48 * w.real, 89 + 48 * w.imag

        stroke([(x - 65, 89), (x + 65, 89)], line, 0.65)
        stroke([(x, 27), (x, 151)], line, 0.65)
        stroke([pt(i) for i in range(433)], green, 1.7)
        for i in range(0, 432, 36):
            dot(*pt(i), 1.9, copper)
        text(x, 8, cap, 9, ink, "mid")
    writer.save()


def maps_holdout():
    start("maps-holdout", 205)
    data = json.loads((ROOT / "benchmarks/maps.json").read_text())
    text(5, 190, "Maximum sampled wall error", 11, ink, bold=True)
    rows = data["cases"]

    def x(i):
        return 49 + 20.1 * i

    def y(v):
        return 28 + 45.5 * (log10(v) + 3)

    block(x(16) - 9, 22, 78, 151, pale)
    text(x(17.5), 184, "Higher degree", 8.6, gray, "mid")
    for val in (1, 0.1, 0.01, 0.001):
        stroke([(35, y(val)), (441, y(val))], line, 0.6)
        text(30, y(val) - 3, format(val, "g"), 8.4, gray, "right")
    for i, r in enumerate(rows):
        q = [y(r[key]["wall_error"]) for key in ("fixed", "adaptive")]
        stroke([(x(i), q[0]), (x(i), q[1])], ink, 0.65)
        dot(x(i), q[0], 2.65, "#ffffff", green, 1.15)
        dot(x(i), q[1], 1.9, copper)
        text(x(i), 8, str(i + 1), 8, gray, "mid")
    dot(203, 193, 2.65, "#ffffff", green, 1.15)
    text(209, 190, "Fixed", 8.6, ink)
    dot(250, 193, 1.9, copper)
    text(256, 190, "Adaptive", 8.6, ink)
    writer.save()


def pole_resolution():
    """Wall distance and measured response versus feature width."""
    start("pole-resolution", 193)
    data = json.loads((ROOT / "benchmarks/poles.json").read_text())
    text(6, 178, "How rapidly does the signal disappear?", 11, ink, bold=True)
    for i, color, heading in ((0, green, "Wall distance"), (1, copper, "Measured gap")):
        x0 = (244, 343)[i]
        stroke([(x0, 181), (x0 + 13, 181)], color, 1.65)
        text(x0 + 17, 178, heading, 8.6, color, bold=True)
    for panel, m in enumerate((1, 2)):
        start_x = 45 + 220 * panel
        rows = data["cases"][7 * panel : 7 * (panel + 1)]
        text(
            start_x,
            152,
            ["One pole on each wall", "Two poles on each wall"][panel],
            9,
            ink,
            bold=True,
        )

        def point(j, y, start_x=start_x):
            return start_x + 26.5 * j, 132 + 23 * log10(y)

        for exponent in range(6):
            x, y = point(0, 10.0**-exponent)
            stroke([(x, y), (x + 159, y)], line, 0.55)
            text(
                x - 5,
                y - 3,
                ["1", "0.1", "0.01", "0.001", "0.0001", "0.00001"][exponent],
                7.4,
                gray,
                "right",
            )
        for key, color in (("wall_distance", green), ("grid_peak", copper)):
            pts = [point(j, row[key] / rows[0][key]) for j, row in enumerate(rows)]
            stroke(pts, color, 1.5)
            for x, y in pts:
                dot(x, y, 2.15, "#ffffff", color, 1.18)
        for j in (0, 2, 4, 6):
            text(point(j, 1)[0], 3, format(rows[j]["width"], ".3f"), 7.7, gray, "mid")
        text(start_x + 159, 152, "s = " + str(rows[0]["smoothness"]), 7.7, gray, "right")
    writer.save()


def feedback():
    """The minimax bounds and the arcs used to attain them."""
    from math import cos, pi, sin

    start("feedback", 196)
    data = json.loads((ROOT / "proofs/feedback.json").read_text())["bounds"]
    text(5, 181, "How many power readings guarantee a decision?", 11, ink, bold=True)
    text(5, 166, "The two intervals enclose the optimal worst-case budgets.", 9, gray)
    stroke([(250, 4), (250, 154)], line, 0.65)
    for j, (label, key, color) in enumerate(
        [("Feedback", "adaptive", green), ("Fixed", "fixed", copper)]
    ):
        y = 129 - 45 * j
        left, right = data[key]
        text(4, y - 3, label, 9.1, color, bold=True)
        stroke([(60, y), (231, y)], line, 0.7)
        stroke([(60 + 2.85 * left, y), (60 + 2.85 * right, y)], color, 3)
        for n in [left, right]:
            x = 60 + 2.85 * n
            dot(x, y, 3.2, "#ffffff", color, 1.4)
            text(x, y + 9, str(n), 9.4, color, "mid", True)
    for i in range(0, 61, 10):
        x = 60 + i * 2.85
        stroke([(x, 62), (x, 66)], gray, 0.5)
        text(x, 50, str(i), 8, gray, "mid")
    text(5, 27, "A feedback protocol needs at most 28.", 9, ink, bold=True)
    text(5, 12, "Every fixed list needs at least 48.", 9, ink, bold=True)
    # The first controls localize a doubled angle. Draw the worst
    # remaining interval, with centers of the 12 prescribed cells.
    cx, cy, r = 347, 97, 49

    def polar(t, scale=1):
        return cx + r * scale * cos(t), cy + r * scale * sin(t)

    dot(cx, cy, r, "#ffffff", line, 0.8)
    for t in [-pi / 6, pi / 6]:
        stroke([(cx, cy), polar(t)], green, 0.75)
    stroke([polar((j / 36 - 0.5) * pi / 3) for j in range(37)], green, 3.4)
    for j in range(12):
        t = ((j + 0.5) / 12 - 0.5) * pi / 3
        dot(*polar(t, 1.12), 1.65, green)
    stroke([(cx, cy), polar(pi)], copper, 1.2, [3, 2])
    dot(cx, cy, 2.3, ink)
    dot(*polar(pi), 3.1, copper)
    text(cx + 32, cy + 1, "60°", 8, green, "mid", True)
    text(cx - 31, cy + 9, "retry", 8, copper, "mid", True)
    text(347, 27, "12 cells cover the remaining arc.", 8.6, ink, "mid", True)
    text(347, 12, "A single switch resolves a sign conflict.", 8.3, gray, "mid")
    writer.save()


def band_example():
    """Two exact conductivity profiles and the counting intervals."""
    import sys
    from math import asinh, atan2, cos

    if str(ROOT) not in sys.path:
        sys.path.insert(0, str(ROOT))
    from inverse_physics.band_solver import profile

    start("power-bands", 210)
    text(4, 195, "Which pattern is hidden in the same disk?", 11, ink, bold=True)
    text(4, 180, "Both disks have the same size, interface and radial mean conductivity.", 9, gray)

    def texture(x):
        q = profile(x)
        n = 342
        pixels = []
        for row in range(n):
            for col in range(n):
                u, v = (2 * col + 1) / n - 1, 1 - (2 * row + 1) / n
                r = (u * u + v * v) ** 0.5
                if r > 1:
                    pixels.append((255, 255, 255))
                    continue
                theta = atan2(v, u)
                val = sum(float(a) * r**j * cos(k * theta) for (j, k), a in q.items()) / 100
                s = min(1, abs(asinh(2 * val)) / asinh(70))
                end = (2, 109, 95) if val > 0 else (183, 66, 13)
                pixels.append(tuple(round(b + s * (t - b)) for b, t in zip((238, 242, 241), end)))
        im = Image.new("RGB", (n, n))
        im.putdata(pixels)
        return ImageReader(im)

    for loc, x, lab in [(57, (0, 1, 0, 0), "Order 2"), (171, (0, 0, 0, 1), "Order 4")]:
        writer.drawImage(texture(x), loc - 49, 61, 98, 98)
        arc = [
            (loc + 49 * cos(i * 0.01), 110 + 49 * cos(i * 0.01 - 1.570796326795))
            for i in range(631)
        ]
        stroke(arc, "#9aaaa8", 0.52)
        text(loc, 48, lab, 8.8, ink, "mid", True)
    text(6, 28, "Change from conductivity 2", 8.5, gray)
    for i, p in enumerate((-0.99, -0.66, -0.33, 0, 0.33, 0.66, 0.99)):
        tint = (2, 109, 95) if p > 0 else (183, 66, 13)
        color = "#%02x%02x%02x" % tuple(
            round(b + abs(p) * (t - b)) for b, t in zip((238, 242, 241), tint)
        )
        block(7 + 31 * i, 10, 31, 9, color)
    text(8, 4, "lower", 7.6, copper)
    text(224, 4, "higher", 7.6, green, "right")
    stroke([(236, 3), (236, 166)], line, 0.75)
    text(249, 151, "Guaranteed reading budgets", 9.7, ink, bold=True)
    data = json.loads((ROOT / "proofs/power.json").read_text())
    for plan, name, col, y in (
        ("adaptive", "With feedback", green, 123),
        ("fixed", "Fixed currents", copper, 81),
    ):
        a, b = data[plan]
        text(249, y, name, 8.8, col, bold=True)
        text(443, y, f"{a:,} to {b:,}", 9.2, ink, "right", True)

        def pos(x):
            return 252 + 182 * log10(x / 20) / 2

        stroke([(252, y - 12), (434, y - 12)], line, 1)
        stroke([(pos(a), y - 12), (pos(b), y - 12)], col, 4)
        for u in (a, b):
            dot(pos(u), y - 12, 2, "#ffffff", col, 1)
    for n in (20, 50, 100, 200, 500, 1000, 2000):
        x = pos(n)
        stroke([(x, 52), (x, 56)], gray, 0.65)
        if n in (20, 50, 100, 500, 2000):
            text(x, 42, format(n, ","), 7.8, gray, "mid")
    text(249, 23, "A single loss of power per current.", 8.8, ink)
    text(249, 9, "Same noise and current limit on both plans.", 8.8, ink)
    writer.save()


def wave_menu():
    """Response matrix on the designated axes and the actual transcript for wall 47."""
    from math import hypot

    d = json.loads((ROOT / "proofs/receiver-plan.json").read_text())
    start("wave-menu", 241)
    text(3, 227, "64 walls under one plane wave", 11, ink, bold=True)
    text(257, 227, "Six readings find wall 47", 11, ink, bold=True)
    unit = d["unit"]

    def tone(g, pos):
        a = min(1.0, max(0.0, g))
        k = (12, 108, 97) if not pos else (178, 73, 14)
        return "#" + "".join(
            f"{round((1 - a) * v + a * b):02x}" for v, b in zip((238, 243, 241), k)
        )

    for j, row in enumerate(d["tests"]):
        x, y = row["normal"]
        d0 = row["twice_threshold"] / 2
        for i, (u, v) in enumerate(row["predictions"]):
            signed = (x * u + y * v - d0) / (unit * hypot(x, y))
            block(
                25 + j * 3.2, 202 - 2.7 * (i + 1), 3.23, 2.73, tone(abs(signed) / 0.7, signed > 0)
            )
    for val in (1, 16, 32, 48, 64):
        text(18, 202 - 2.7 * (val - 0.5) - 3, str(val), 8, gray, "right")
    for val in (1, 16, 32, 48, 63):
        text(25 + 3.2 * (val - 0.5), 17, str(val), 8, gray, "mid")
    text(126, 3, "Receiver in increasing angle order", 8.5, ink, "mid")
    for val, name, x in ((False, "Below threshold", 26), (True, "Above threshold", 128)):
        block(x, 209, 9, 7, tone(0.82, val))
        text(x + 13, 209, name, 8, gray)
    text(259, 207, "Angle", 8, gray)
    text(308, 207, "Surviving labels", 8, gray)
    text(444, 207, "Count", 8, gray, "right")
    lo, hi = 1, 64
    for j in range(6):
        mid = (lo + hi) // 2
        row = d["tests"][mid - 1]
        ylim = 186 - 26 * j
        color = copper if 47 > mid else green
        text(259, ylim - 3, f"{row['slot'] * 360 / 4096:.2f}°", 8.7, ink)
        block(308, ylim - 3.5, 102, 7, pale)
        block(308 + (lo - 1) * 102 / 64, ylim - 3.5, (hi - lo + 1) * 102 / 64, 7, "#bed3ce")
        if 47 > mid:
            lo = mid + 1
        else:
            hi = mid
        block(308 + (lo - 1) * 102 / 64, ylim - 5.5, (hi - lo + 1) * 102 / 64, 11, color)
        text(444, ylim - 3, str(hi - lo + 1), 9, ink, "right", True)
    stroke([(259, 39), (444, 39)], line, 0.75)
    text(259, 23, "Each answer keeps one whole side.", 8.3, gray)
    text(259, 9, "The last reply separates walls 47 and 48.", 8.3, gray)
    writer.save()


def wall_detail():
    """Common frame plus radial ripple, with the checked all-angle separation."""
    from math import cos, pi

    data = json.loads((ROOT / "proofs/relative.json").read_text())
    start("ripple-gap", 203)
    text(2, 188, "Two walls with the same low moments", 10, ink, bold=True)
    text(235, 188, "Largest complex signal gap", 10, ink, bold=True)
    for j, row in enumerate(data["samples"][::2]):
        m = row["order"]
        yc = 145 - 54 * j
        text(2, yc + 16, "Order " + str(m), 8.6, ink, bold=True)
        text(211, yc + 16, "1 / " + row["radial_gap"].split("/")[1], 8.5, gray, "right")
        # Displacements are displayed against their common reference and rescaled
        # by each pair's common half-gap. The horizontal axis covers a full turn.
        for sign, col in ((1, green), (-1, copper)):
            stroke(
                [
                    (3 + 208 * i / 1792, yc + 10 * sign * cos(2 * pi * m * i / 1792))
                    for i in range(1793)
                ],
                col,
                0.66,
            )
    text(2, 5, "Each pair shown at its own vertical scale.", 8.3, gray)

    def y(v):
        return 27 + (v + 60) * 2.8

    def x(m):
        return 269 + 4.22 * (m - 20)

    for exp in (-10, -20, -30, -40, -50, -60):
        stroke([(264, y(exp)), (442, y(exp))], line, 0.6)
        text(260, y(exp) - 3, f"1e{exp}", 7.5, gray, "right")
    pts = []
    for row in data["samples"]:
        m = row["order"]
        pts.append((x(m), y(log10(row["gap_max"] / data["scale"]))))
        text(x(m), 16, str(m), 7.8, gray, "mid")
    stroke(pts, green, 1.6)
    for a, b in pts:
        dot(a, b, 2.6, "#ffffff", green, 1.5)
    text(354, 3, "Ripple order", 8, gray, "mid")
    writer.save()


if __name__ == "__main__":
    for fun in (
        rates,
        waves,
        maps,
        principle,
        explore,
        probe,
        strip,
        shape,
        mask,
        acoustic,
        pressure_paths,
        two_drives,
        one_sided,
        heat_budget,
        twin_directions,
        mapped_walls,
        maps_holdout,
        pole_resolution,
        feedback,
        band_example,
        wave_menu,
        wall_detail,
    ):
        fun()
