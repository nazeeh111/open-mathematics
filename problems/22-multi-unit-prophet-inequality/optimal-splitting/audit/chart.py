"""Render the small reader's figure from validated intervals, without dependencies."""
from fractions import Fraction as Q
from pathlib import Path
import re
import sys

data = Path(__file__).resolve().parents[1] / "verified" / "check.txt"
chart = data.parents[1] / "share.svg"
data_rows = re.findall(r"^([a-z]+) fraction recovered \[([\d.]+), ([\d.]+)\]$",
                       data.read_text(), re.M)
labels = ("Beta split", "Sort at one slot and one pass", "Sort throughout")


def pct(x):
    return f"{round(10000*x)/100:.2f}%"


def pos(x):
    return 328 + (100*x - 48)*70


def svg():
    if [v[0] for v in data_rows] != ["beta", "last", "sorted"]:
        raise ValueError("unexpected result order")
    a = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 880 264" role="img"',
         '     aria-labelledby="title desc">',
         '<title id="title">How much of the gain from four draws does the shorter rule recover?</title>',
         '<desc id="desc">The beta split recovers 49.76 percent. Sorting with one slot and one pass left recovers 50.24 percent. Sorting throughout recovers 52.40 percent.</desc>',
         '<rect width="880" height="264" fill="white"/>',
         '<g font-family="Georgia, Times New Roman, serif" font-size="20" fill="#192b37">',
         '<text x="18" y="33" font-weight="bold">How much of the gap does each rule recover?</text>']
    for i in range(48, 56):
        x = pos(Q(i, 100))
        style = ('stroke="#4c6068" stroke-dasharray="5 4" stroke-width="1.8"'
                 if i == 50 else 'stroke="#d9dfe1"')
        a += [f'<path d="M{x} 61V212" {style}/>',
              f'<text x="{x}" y="239" text-anchor="middle" font-size="18">{i}%</text>']
    for i, (_, l, h) in enumerate(data_rows):
        L, H = Q(l), Q(h)
        if pct(L) != pct(H) or not Q(48, 100) < L <= H < Q(55, 100):
            raise ValueError("axis or rounding")
        if pct(L) != ("49.76%", "50.24%", "52.40%")[i]:
            raise ValueError("description mismatch")
        color = ("#204f70", "#9d3e14", "#183038")[i]
        x, y = float(pos((L+H)/2)), 86+i*51
        x_label = x-14 if i == 0 else x+18
        anchor = "end" if i == 0 else "start"
        shape = ['<circle r="6"/>','<path d="M0 -8L8 0 0 8 -8 0Z"/>',
                 '<rect x="-6" y="-6" width="12" height="12"/>'][i]
        a += [f'<text x="18" y="{y+6}">{labels[i]}</text>',
              f'<g transform="translate({x:.3f} {y})" fill="{color}">{shape}</g>',
              f'<text text-anchor="{anchor}" x="{x_label:.3f}" y="{y+6}" fill="{color}" font-weight="bold" '
              f'stroke="white" stroke-width="4" paint-order="stroke">{pct(L)}</text>']
    return "\n".join(a + ['<path d="M328 212H818" stroke="#70838c"/>', '</g>', '</svg>', ''])


if __name__ == "__main__":
    if sys.argv[1:] == ["--check"]:
        if chart.read_text() != svg():
            raise ValueError("figure differs from the certificate")
        print("All three points and rounded labels match the certified intervals.")
    elif len(sys.argv) == 1:
        sys.stdout.write(svg())
    else:
        raise SystemExit("use --check or redirect stdout to share.svg")
