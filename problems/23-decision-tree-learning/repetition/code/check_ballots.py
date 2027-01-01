"""Regenerate the five-voter illustration and check the page's tree data.

Run from repetition/code with Python 3.10+. The optional --write flag
updates the two presentation assets from the actual runs of popular.py.
"""

import json
from fractions import Fraction
from pathlib import Path
from sys import argv

from popular import learn_unate, predict


def majority(x):
    return int(x.bit_count() >= 3)


def deciding(i):
    return {x for x in range(32) if majority(x) != majority(x ^ i)}


def data():
    rows = [(x, majority(x)) for x in range(32)]
    values = []
    for m in (0, 1, 2, None):
        fit = learn_unate(5, rows, s=20, r=20, epsilon=Fraction(1, 4), m=m)
        assert not fit.capped and not fit.counts.queries
        wrong = [x for x, y in rows if predict(fit.tree, x) != y]
        assert fit.sample_error == Fraction(len(wrong), 32)
        assert fit.estimated_cost == fit.sample_error
        values.append(dict(tree=fit.tree, states=fit.counts.states, splits=fit.counts.splits,
                           leaves=fit.leaves, wrong=wrong))
        print(f"m={m if m is not None else 'D'}  {fit.counts.states} faces, "
              f"{fit.counts.splits} splits, {fit.leaves} leaves, {len(wrong)} errors")
    assert values[2] == values[3]
    assert all(len(deciding(i)) == 12 for i in (1, 2, 4, 8, 16))
    assert deciding(8) & {x for x in range(32) if x & 7 == 1} == {17, 25}
    assert 25 in values[1]['wrong']
    return values


def drawing(values):
    ink, teal, rust, face = "#173348", "#00635e", "#923a17", "#e1f3ee"
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 840 407" role="img" '
           'aria-labelledby="title desc">',
           '<title id="title">When can voter D change the result?</title>',
           '<desc id="desc">Circles mark the 12 ballots on which changing D flips the '
           'outcome. Two lie in the row with first three votes 100. '
           'The row contains four ballots in all.</desc>',
           '<rect width="840" height="407" rx="8" fill="#fafaf7"/>',
           f'<g font-family="Arial, Helvetica, sans-serif" fill="{ink}">']

    def text(x, y, label, size=18, color=ink, anchor="start", bold=False, serif=False):
        font = ' font-family="Georgia, serif"' if serif else ''
        weight = ' font-weight="bold"' if bold else ''
        out.append(f'<text x="{x}" y="{y}" font-size="{size}" text-anchor="{anchor}" '
                   f'fill="{color}"{weight}{font}>{label}</text>')

    text(30, 40, 'When does the fourth vote matter?', 29, bold=True, serif=True)
    text(31, 70, 'One cell per ballot. A dot means changing D reverses the result.', 17)
    text(53, 110, 'ABC', 16, anchor="middle", bold=True)
    text(325, 110, 'DE', 16, bold=True)
    for j, bits in enumerate(('00', '01', '10', '11')):
        text(116+56*j, 110, bits, 17, anchor="middle")
    for row in range(8):
        label = f'{row:03b}'
        y = 132+33*row
        if label == '100':
            out.append(f'<rect x="17" y="{y-16}" width="307" height="32" rx="4" fill="{face}" '
                       f'stroke="{teal}" stroke-width="1.5"/>')
        text(53, y+6, label, 17, anchor="middle", bold=label == '100')
        for j in range(4):
            x = 116+56*j
            word = int((label+f'{j:02b}')[::-1], 2)
            if word in deciding(8):
                out.append(f'<circle cx="{x}" cy="{y}" r="8" fill="{teal}"/>')
            else:
                out.append(f'<path d="M{x-6} {y}h12" stroke="#85949a" stroke-width="2"/>')
    out.append(f'<path d="M324 264 H361 V161 H396" stroke="{teal}" stroke-width="2" fill="none"/>')
    text(408, 118, 'After the first three votes are 100', 19, bold=True)
    for y, ratio, alt, color in ((169, '2 of 4', 'ballots in this row', teal),
                                 (225, '2 of 12', 'deciding ballots for D', rust)):
        text(409, y, ratio, 29, color, bold=True, serif=True)
        text(524, y, alt, 18)
    text(409, 268, 'D matters on half the row. Yet the row holds', 17)
    text(409, 292, 'only one sixth of all D’s deciding ballots.', 17)
    text(409, 338, 'A quarter excludes this split.', 18, rust, bold=True)
    text(409, 364, f'An eighth keeps it and gives {len(values[2]["wrong"])} errors here.', 18, teal, bold=True)
    return '\n'.join(out+['</g>', '</svg>', ''])


if __name__ == '__main__':
    runs = data()
    site = Path(__file__).resolve().parents[1] / 'votes'
    chart = site / 'ballots.svg'
    trees = site / 'trees.js'
    snippet = '"use strict";\n// Reproduce with python3 -B check_ballots.py --write\n'
    snippet += 'const voteTrees = ' + json.dumps(runs, indent=2) + ';\n'
    snippet += 'if (typeof module !== "undefined") module.exports = voteTrees;\n'
    assert argv[1:] in ([], ['--write'])
    for path, expected in ((chart, drawing(runs)), (trees, snippet)):
        if argv[1:]:
            path.write_text(expected, encoding='utf-8')
        assert path.read_text(encoding='utf-8') == expected, path
    print("All 32 ballots, four fits and both presentation assets agree")
