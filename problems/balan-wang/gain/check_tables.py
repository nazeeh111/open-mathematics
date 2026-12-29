"""Compare both tables and the successive-width diagram to rational computations."""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import re

from check_powers import ONE, Powers, profile, require, verify

HERE = Path(__file__).resolve().parent


def article():
    for directory in (HERE.parent, HERE.parents[1]):
        path = directory / 'gain.tex'
        if path.is_file():
            return path
    raise ValueError('give the path to gain.tex')


def pair(p):
    return f'$({p.main},{p.slack})$'


def nearest(q):
    m = round(100*q)
    return f'{m//100}.{m%100:02d}'


def check(text):
    denominators, selections, measures = [], [], []
    for nu in (1, 2):
        params, orders, m, gamma, eta, coef, first, wide, w = profile(nu)
        exps = verify(nu)
        denominators.append(m.main)
        selections.append([x.main for x in (ONE/gamma, eta, coef, w[0], first, wide)])
        for j, a, b in zip(orders, w, w[1:]+[wide], strict=True):
            density = exps[f'density {j}']
            require(density < Powers(0), 'failed comparison')
            measures.append(' & '.join([str(nu), str(j), pair(a), pair(b), pair(density)]) + r'\\')
        if nu == 2:
            def power(j, b):
                return (gamma.main+params.u+j)/params.theta+b.main

            direct = nearest(power(orders[0], wide))
            require(text.count('required power $'+direct+'$') == 1, 'single interval')
            alternate = [nearest(power(j, b)) for j, b in zip(orders, w[1:]+[wide], strict=True)]
            fig = re.search(r'\\foreach \\a/\\b/\\order/\\power in \{([^}]+)\}', text)
            require(fig, 'missing width figure')
            segments = [record.split('/') for record in fig.group(1).split(',')]
            require(len(segments) == len(orders), 'number of intervals')
            edge = F(0)
            for (left, right, p, q), j, z in zip(segments, orders, alternate, strict=True):
                require(F(left) == edge and F(right) > edge and int(p) == j and q == z,
                        'order or required power in illustration')
                edge = F(right)

    table = text.split(r'\label{tab:powers}', 1)[1].split(r'\bottomrule', 1)[0]
    rows = [line for line in table.splitlines() if line.endswith(r'\\') and line.count('&') == 3][1:]
    require(len(rows) == len(selections[0]), 'first table length')
    for row, (x, y) in zip(rows, zip(*selections), strict=True):
        require(row.endswith('& $'+str(x)+'$ & $'+str(y)+r'$\\'), 'first table powers')
    second = text.split(r'\label{tab:margins}', 1)[1].split(r'\bottomrule', 1)[0]
    src = [line for line in second.splitlines() if re.match(r'^[12] & \d+ &', line)]
    require(src == measures, 'second table powers')
    a, b = denominators
    require(f'N_1={a},'+r'\quad '+f'N_2={b}' in text, 'parameters in theorem')
    require(str(1/a) in text and str(1/b) in text and str(1/(2+1/b)) in text,
            'theorem or summability power')
    return len(rows), len(measures)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path, nargs='?')
    args = parser.parse_args()
    a, b = check((args.input or article()).read_text(encoding='utf-8'))
    print(f'Both tables ({a} and {b} rows), the figure and the powers match.')
