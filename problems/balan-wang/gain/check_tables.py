"""Check the proof's exponent table and the coordinates of both data diagrams."""
import csv
import re
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path

from check_powers import COVER, SPECIAL, check_cover, delta, limits, require

HERE = Path(__file__).resolve().parent


def article():
    for directory in (HERE.parent, HERE.parents[1]):
        path = directory / 'gain.tex'
        if path.is_file():
            return path
    raise ValueError('give the path to gain.tex')


def nearest(q):
    m = round(100*q)
    return f'{m//100}.{m%100:02d}'


def check_weights(text):
    start = text.rindex(r'\begin{tikzpicture}', 0, text.index(r'\label{fig:weights}'))
    picture = text[start:text.index(r'\end{tikzpicture}', start)]
    points = picture.split(r'\foreach \ux/\uy/\ax/\ay/\bx/\by in {')[1].split('}')[0]
    points = [tuple(map(F, s.strip().split('/'))) for s in points.split(',')]
    require(len(points) == 2, "comparison panels")
    with (HERE/'weights.csv').open(newline='') as f:
        data = list(csv.DictReader(f))
    for panel, name in enumerate(('random-4', 'free-4')):
        plot = []
        rows = [r for r in data if r['case'] == name]
        require([r['candidate'] for r in rows] ==
                ["unit first", "Euclidean weights", "sum weights"], "candidates")
        for row in rows:
            x, y = (F(int(row[k]), int(row['den'])) for k in ('capped_sum', 'capped_euclidean'))
            if row['candidate'] != 'Euclidean weights':
                for v in (x, y):
                    n = round(10**6*v)
                    require(n == round(10**6*(v+F(1, int(row['den'])))) and
                            f"0.{n:06}" in text, "reported data")
            plot.extend([130*x, 145*y] if not panel else
                        [F('6.6')+80*(x-F('0.21')), 112*(y-F('0.145'))])
        require(all(abs(a-b) < F(1, 2000)
                    for a, b in zip(points[panel], plot, strict=True)), "data diagram")
    low = int(rows[0]['capped_sum'])
    high = int(rows[2]['capped_sum'])
    require(round(1000*(1-F(low+1, high))) == round(1000*(1-F(low, high+1))) == 88 and
            r'8.8\%' in text, "coefficient change")


def check_noise(text):
    with (HERE/'noise.csv').open(newline='') as f:
        rows = list(csv.DictReader(f))
    table = text.split(r'\label{tab:noise}', 1)[1].split(r'\bottomrule', 1)[0]
    values = re.findall(r'& \$(0\.\d+)\$ & \$(0\.\d+)\$', table)
    def lookup(case, setting, method, design="unit first"):
        row, = (r for r in rows if r["case"] == case and r["candidate"] == design
                and r["model"] == setting and r["decoder"] == method)
        require(row["trials"] == "8192" and row["seed"] == "122912", "trial plan")
        return row
    methods = ("least squares", "sum two steps", "trim one")
    require(values == [tuple(format(float(lookup("free-4", s, m)["median"]), ".6f")
                             for s in ("background", "mixed")) for m in methods], "noise table")
    first = lookup("random-4", "mixed", "least squares")
    last = lookup("random-4", "mixed", "least squares", "sum weights")
    trimmed = lookup("free-4", "mixed", "trim one", "sum weights")
    for row, key, digits in [(first, "mse", 4), (last, "mse", 4), (last, "change", 4),
                             (last, "paired_se", 4), (trimmed, "median", 6)]:
        require("$"+format(float(row[key]), f".{digits}f")+"$" in text, "noise summary")


def check(text):
    x, orders, n, bound = SPECIAL[1]
    margins = check_cover()
    table = text.split(r'\label{tab:margins}', 1)[1].split(r'\bottomrule', 1)[0]
    got = [s for s in table.splitlines() if s.startswith('$') and ' & ' in s]
    expect = ["$"+"$ & $".join([str(l), str(h), ",".join(map(str, p)), str(g)])+r"$\\"
              for (l, h, p), g in zip(COVER, margins, strict=True)]
    require(got == expect, "interval margins or orders")
    require(f'limiting cost ' + '$'+nearest(limits(x, orders[:1])[0])+'$' in text,
            'single comparison')
    for j, cost in zip(orders, limits(x, orders), strict=True):
        require(f'/{j}/{nearest(cost)}' in text, "diagram step")
    require(r'\Delta='+str(delta(x, orders[0])) in text, 'slope')
    require(' & '.join([str(t) for _, _, t, _ in SPECIAL]) in text, 'limiting powers')
    for _, _, t, d in SPECIAL:
        require(str(1/t) in text and str(1/d) in text, 'gains')
    require(str(1/(2+1/n)) in text and str(1/bound) in text, 'summability')
    check_weights(text)
    check_noise(text)
    return len(expect), len(orders)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path, nargs='?')
    args = parser.parse_args()
    a, b = check((args.input or article()).read_text(encoding='utf-8'))
    print(f'{a} interval margins, {b} comparisons, powers, two sensor panels and the noise summary match.')
