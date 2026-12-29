"""Derive the reader's diagram from the two certified quadratic limits."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys


def profile(shift):
    # Intervals from Theorem 1.4, including the credit replacement.
    corner = list(product((626, 650), (3257, 3258), (0, 10)))
    def score(j, b, c, e):
        return Q(b*(j-shift)**2-c*j+e, 10000)
    end = 5 if shift == 0 else 10
    best = shift+3
    for j in range(12):
        for b, c, e in corner:
            u = score(j, b, c, e)
            if 1 <= j <= end:
                if not u < 0:
                    raise ValueError("wrong sign inside")
            elif not (u > 0 or j == shift == 0 and e == 0):
                raise ValueError("wrong sign outside")
            if j != best and not score(best, b, c, e) < u:
                raise ValueError("wrong minimizer")
    # The perturbation from credit replacement is strictly positive.
    # The step at the right edge and all later steps have positive sign.
    if not 626*(2*(end+1-shift)+1) > 3258 or not 16*626 > 3*3258:
        raise ValueError("terminal or obstruction margin")
    return end, best


def diagram():
    ink = "#162e3a"
    blue = "#124e70"
    rust = "#9b3c19"
    shade = "#d8e3e9"
    items = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 940 314" role="img"',
             '     aria-labelledby="title desc">',
             '<title id="title">One law for ten consecutive horizons</title>',
             '<desc id="desc">For two choices and large n, the law built at n has ratio below the '
             'n-draw infimum at offsets one through five. Its minimum is at three. '
             'Building the law at n plus three covers offsets one through ten, with a minimum '
             'at six. No law covers both one and eleven.</desc>',
             '<rect width="940" height="314" fill="white"/>',
             f'<g font-family="Georgia, Times New Roman, serif" font-size="21" fill="{ink}">',
             '<text x="23" y="38" font-weight="bold" font-size="26">How many extra draws can one law cover?</text>',
             '<text x="23" y="71">Two choices, with the same benchmark for every test</text>',
             '<text x="23" y="118" font-style="italic">Extra draws</text>']
    def col(j):
        return 244+59*j
    for j in range(12):
        x = col(j)
        items.extend([f'<path d="M{x} 133V241" stroke="{shade}"/>',
                      f'<text x="{x}" y="118" text-anchor="middle">{j}</text>'])
    for shift, label, y in [(0, 'n', 158), (3, 'n + 3', 220)]:
        last, lowest = profile(shift)
        items.extend([f'<text x="23" y="{y+7}">Law built at <tspan font-style="italic">{label}</tspan></text>',
                      f'<path d="M{col(0)} {y}H{col(11)}" stroke="#a7b7be" stroke-width="2"/>',
                      f'<path d="M{col(1)} {y}H{col(last)}" stroke="{blue}" stroke-width="4"/>'])
        for j in range(12):
            if 1 <= j <= last:
                items.append(f'<circle cx="{col(j)}" cy="{y}" r="8" fill="{blue}"/>')
            else:
                items.append(f'<circle cx="{col(j)}" cy="{y}" r="7" fill="white" '
                             f'stroke="{rust}" stroke-width="3"/>')
        items.append(f'<circle cx="{col(lowest)}" cy="{y}" r="15" fill="none" '
                     f'stroke="{blue}" stroke-width="2"/>')
    items.extend(['<g font-size="19">',
                  f'<circle cx="33" cy="280" r="7" fill="{blue}"/>',
                  '<text x="51" y="286">Below benchmark</text>',
                  f'<circle cx="292" cy="280" r="7" fill="white" stroke="{rust}" stroke-width="3"/>',
                  '<text x="310" y="286">Above benchmark</text>',
                  f'<circle cx="570" cy="280" r="7" fill="{blue}"/>',
                  f'<circle cx="570" cy="280" r="13" fill="none" stroke="{blue}" stroke-width="2"/>',
                  '<text x="593" y="286">Smallest ratio for this law</text>',
                  '</g>', '</g>', '</svg>'])
    return "\n".join(items)+"\n"


if __name__ == "__main__":
    answer = diagram()
    if sys.argv[1:] == ["--check"]:
        path = Path(__file__).resolve().parents[1]/"horizons.svg"
        if path.read_text(encoding="utf-8") != answer:
            raise ValueError("diagram does not agree with the interval tests")
        print("The two rows, minima and obstruction margin agree with the paper.")
    elif len(sys.argv) == 1:
        print(answer, end="")
    else:
        raise SystemExit("use --check or redirect stdout to horizons.svg")
