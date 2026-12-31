"""Draw the repository cover animation from the acoustic solver outputs.

Run with Python, NumPy and Pillow after python -m benchmarks.preview.
Optional --frames DIR emits selected PNGs for local inspection.
"""

import argparse
import json
from functools import lru_cache
from pathlib import Path

import numpy as np
from PIL import Image, ImageDraw, ImageFont

BASE = Path(__file__).resolve().parents[1]
S = 2
W, H = 1080, 494
TAU = 2 * np.pi
paper = "#f6f7f4"
ink = "#122b2d"
gray = "#556768"
teal = "#00715d"
copper = "#af4b13"
white = "#fcfaf3"
sea = "#12282d"
gold = "#ffd78e"


@lru_cache(None)
def face(size, style):
    names = {
        "body": ["Arial.ttf", "DejaVuSans.ttf", "LiberationSans-Regular.ttf"],
        "bold": ["Arial Bold.ttf", "DejaVuSans-Bold.ttf", "LiberationSans-Bold.ttf"],
        "serif": ["Georgia.ttf", "DejaVuSerif.ttf", "LiberationSerif-Regular.ttf"],
        "mono": ["Menlo.ttc", "DejaVuSansMono.ttf", "LiberationMono-Regular.ttf"],
    }
    for n in names[style]:
        try:
            return ImageFont.truetype(n, size * S)
        except OSError:
            pass
    raise RuntimeError("An Arial, Georgia and Menlo set or equivalent fallback fonts is required.")


def P(values):
    return tuple(round(float(t) * S) for t in values)


def scene(j, data, field, trace):
    phase = TAU * j / 24
    end = j >= 44
    show = j >= 22
    progress = min((j + 5) / 26, 1)
    canvas = Image.new("RGB", (S * W, S * H), paper)
    c = ImageDraw.Draw(canvas)

    def label(x, y, value, size, col, style="body", right=False):
        f = face(size, style)
        bbox = c.textbbox(P((x, y)), value, font=f, anchor="ra" if right else "la")
        if bbox[0] < 0 or bbox[2] > S * W or bbox[3] > S * H:
            raise ValueError((value, bbox))
        c.text(P((x, y)), value, font=f, fill=col, anchor="ra" if right else "la")

    def line(x, y, u, v, col, width=1):
        c.line(P((x, y, u, v)), fill=col, width=round(S * width))

    def dot(x, y, r, fill, stroke=None, width=1):
        c.ellipse(P((x - r, y - r, x + r, y + r)), fill=fill, outline=stroke, width=int(S * width))

    n = field["n"]
    span = field["extent"]
    gain = field["gain"]
    val = (
        np.array(field["real"]) * np.cos(phase) + np.array(field["imaginary"]) * np.sin(phase)
    ).reshape(n, n) / gain
    palette = np.array(
        [
            [215, 116, 55],
            [158, 76, 41],
            [71, 54, 44],
            [20, 42, 46],
            [16, 83, 84],
            [15, 133, 122],
            [116, 205, 177],
        ],
        float,
    )
    pixels = np.stack(
        [np.interp(val, [-1.8, -1.1, -0.5, 0, 0.36, 0.95, 1.8], channel) for channel in palette.T],
        axis=-1,
    )
    fieldimg = Image.fromarray(np.uint8(pixels)).resize((H * S, H * S), Image.Resampling.BICUBIC)
    canvas.paste(fieldimg, (0, 0))
    r = (H - 1) / 2
    cx, cy, major, minor, angle = data["ellipses"][0]["truth"]

    def at(z):
        return (r + r * z.real / span, r - r * z.imag / span)

    center = cx + 1j * cy
    t = np.linspace(0, TAU, 361)
    curve = center + (major * np.cos(t) + 1j * minor * np.sin(t)) * np.exp(1j * angle)
    c.polygon([P(at(v)) for v in curve], fill=sea)
    if show:
        c.line([P(at(z)) for z in curve], fill=white, width=4)
        f = np.sqrt(major**2 - minor**2) * np.exp(1j * angle)
        p1, p2 = at(center - f), at(center + f)
        line(*p1, *p2, gold, 1.5)
        for a, b in (p1, p2):
            dot(a, b, 4, gold)
    else:
        dot(*at(center), 98, sea, "#d2e8dd", 1)
        label(261, 197, "?", 41, white, "serif", True)
        label(200, 255, "Hidden region", 17, "#a3c8c1")
    samples = data["train_indices"]
    for i, k in enumerate(samples):
        u = k * TAU / 192
        x, y = r + 203 * np.cos(u), r - 203 * np.sin(u)
        dot(
            x,
            y,
            4.2 if (i + 1) / len(samples) <= progress else 2.4,
            white if (i + 1) / len(samples) <= progress else sea,
            sea if (i + 1) / len(samples) <= progress else white,
            1,
        )
    c.rectangle(P((0, H - 32, H, H)), fill=sea)
    label(16, H - 24, "Simulated pressure", 14, white, "body")
    label(478, H - 24, "k = 4.3", 14, white, "mono", True)

    label(534, 26, "OPEN MATHEMATICS     /     INVERSE PHYSICS", 14, teal, "bold")
    label(532, 59, "One wave, one shape?", 42, ink, "serif")
    label(534, 128, "A plane wave meets a hidden sound-soft wall.", 20, ink)
    label(534, 156, "Can the returning signal reveal its outline?", 20, ink)
    line(534, 208, 1040, 208, "#bccdca")
    text = ["Sample the scattered wave", "Recover the ellipse", "Check unseen directions"][
        int(show) + int(end)
    ]
    label(534, 223, "0" + str(1 + int(show) + int(end)) + "   " + text, 21, ink, "bold")
    label(534, 266, "Complex far field", 15, gray)
    for pos, col, title in [(811, teal, "Real"), (909, copper, "Imaginary")]:
        line(pos, 274, pos + 20, 274, col, 2.4)
        label(pos + 27, 265, title, 15, col)
    x0, x1 = 537, 1036
    mid = 351

    def x(k):
        return x0 + (x1 - x0) * k / 192

    line(x0, mid, x1, mid, "#c5cfca")
    for k in [0, 48, 96, 144, 192]:
        line(x(k), 298, x(k), 404, "#d5dedb", 0.7)
    for idx, col in enumerate([teal, copper]):

        def path(arr, idx=idx):
            return [P((x(k), mid - 28 * arr[k % 192][idx])) for k in range(193)]

        if show:
            c.line(path(field["prediction"][0]), fill=col, width=4, joint="curve")
        if end:
            for k in range(192):
                if k not in samples:
                    dot(x(k), mid - 28 * trace[k][idx], 1.12, col)
        for i, k in enumerate(samples):
            if (i + 1) / len(samples) <= progress:
                dot(x(k), mid - 28 * trace[k][idx], 3.6, paper, col, 1.6)
    label(x0, 407, "0°", 13, gray, "mono")
    label(x1, 407, "360°", 13, gray, "mono", True)
    label(719, 407, "Receiver angle", 13, gray, "mono")
    foot = (
        "12 complex readings"
        if not show
        else "Fit within the ellipse model"
        if not end
        else "180 held out   /   RMS error < 1e-12"
    )
    label(534, 447, foot, 18, teal, "bold")
    return canvas.resize((W, H), Image.Resampling.LANCZOS)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--frames", type=Path)
    args = ap.parse_args()
    data = json.loads((BASE / "benchmarks/ellipses.json").read_text())
    field = json.loads((BASE / "work/preview.json").read_text())
    trace = data["first_samples"]
    assert data["ellipses"][0]["decisions"][0]["holdout_rms"] < 1.0e-12

    def frame(i):
        return scene(i, data, field, trace)

    sample = frame(56)
    if args.frames:
        args.frames.mkdir(exist_ok=True, parents=True)
        for p in [8, 28, 56]:
            frame(p).save(args.frames / ("shot" + str(p) + ".png"))
    dest = BASE / "docs/one-wave.gif"
    palette = sample.quantize(128, method=Image.Quantize.MEDIANCUT)
    frames = [
        frame(i).quantize(palette=palette, dither=Image.Dither.NONE)
        for i in range(72)
        if i % 3 != 2
    ]
    frames[0].save(
        dest,
        save_all=True,
        append_images=frames[1:],
        duration=130,
        loop=0,
        disposal=1,
        optimize=False,
    )
    with Image.open(dest) as f:
        assert f.n_frames == 48 and f.size == (W, H)
        for i in (10, 29, 43):
            f.seek(i)
            f.load()
    print("Wrote", dest.name, dest.stat().st_size, "bytes")


if __name__ == "__main__":
    main()
