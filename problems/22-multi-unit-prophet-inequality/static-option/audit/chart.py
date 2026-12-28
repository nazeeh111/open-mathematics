"""A small figure for the reader's guide. Positions come from interval endpoints."""
from pathlib import Path
from fractions import Fraction as Q
import re
import sys

BASE = Path(__file__).resolve().parents[1]
FILE = BASE/"choices.svg"
REPORT = BASE/"verified"/"envelope.txt"
POINTS = [
    ("Sorted means", "Shortened rule alone", "89.9726%", "rust"),
    ("Best guarantee for randomized cutoffs", "Random cutoffs, best mixture", "89.9925%", "rust"),
    ("Sorted means with 20 percent cutoff", "Mean cutoffs, 1% on top fifth", "90.0369%", "navy"),
    ("Best guarantee for means", "Mean cutoffs, best mixture", "90.0408%", "navy"),
]


def label(x):
    a, b = divmod(round(10**6*x), 10**4)
    return f"{a}.{b:04d}%"


def data():
    text = REPORT.read_text(encoding="utf-8")
    for key, name, expected, color in POINTS:
        pairs = re.findall("^"+re.escape(key)+r" \[([\d.]+), ([\d.]+)\]$", text, re.M)
        if len(pairs) != 1:
            raise ValueError("missing interval: " + key)
        lo, hi = map(Q, pairs[0])
        if not (Q("0.8996") < lo <= hi < Q("0.9005") and
                label(lo) == label(hi) == expected):
            raise ValueError("axis or rounding for " + key)
        yield name, (lo+hi)/2, expected, color


def render():
    items = list(data())
    desc = ". ".join(f"{name} gives {value}" for name, _, value, _ in items)+"."
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 337" role="img"',
           '     aria-labelledby="title desc">',
           '<title id="title">When does one extra threshold give a 90 percent guarantee?</title>',
           f'<desc id="desc">{desc}</desc>',
           '<rect width="960" height="337" fill="white"/>',
           '<g font-family="Georgia, Times New Roman, serif" font-size="20" fill="#192d38">',
           '<text x="22" y="35" font-size="23" font-weight="bold">Two choices in four offers</text>',
           '<text x="22" y="64" font-size="18">Worst-case reward as a percentage of the expected top-two sum</text>']
    for i, name in enumerate(["89.96", "89.98", "90.00", "90.02", "90.04"]):
        x = 316+119*i
        style = ('stroke="#445d6f" stroke-width="2" stroke-dasharray="6 4"'
                 if i == 2 else 'stroke="#d8dfe2"')
        out.extend([f'<path d="M{x} 87V289" {style}/>',
                    f'<text x="{x}" y="317" text-anchor="middle" font-size="17">{name}%</text>'])
    for i, (name, q, text, color) in enumerate(items):
        x = 316 + (q-Q("0.8996"))*595000
        y = 113+49*i
        tone = "#993912" if color == "rust" else "#15476a"
        symbol = ('<circle r="6"/>' if i in (0, 2) else
                  '<path d="M0 -8L8 0 0 8 -8 0Z"/>')
        dx = -15 if i == 1 else 15
        anchor = "end" if i == 1 else "start"
        out.extend([f'<text x="22" y="{y+6}" font-size="18">{name}</text>',
                    f'<g fill="{tone}" transform="translate({float(x):.3f}, {y})">{symbol}',
                    f'<text x="{dx}" y="6" text-anchor="{anchor}" stroke="white" stroke-width="4" '
                    f'paint-order="stroke" font-weight="bold">{text}</text></g>'])
    out += ['<path d="M316 289H922" stroke="#72848e"/>', '</g>', '</svg>']
    return "\n".join(out)+"\n"


if __name__ == "__main__":
    answer = render()
    if sys.argv[1:] == ["--check"]:
        if FILE.read_text(encoding="utf-8") != answer:
            raise ValueError("wrong SVG")
        print("The four positions and rounded labels match the interval report.")
    elif len(sys.argv) == 1:
        print(answer, end="")
    else:
        raise SystemExit("use --check or redirect stdout to choices.svg")
