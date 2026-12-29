"""Rebuild the tables and paired error bars from the three checked CSV files."""
import argparse
import csv
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

from verify import require

HERE = Path(__file__).resolve().parent


def simplex():
    """At d=3 the strictly increasing test crosses one in this bracket."""
    def residual(n):
        t = Fraction(n, 10**8)
        z = t*t
        return z*(7-3*z)*((1-3*z)**2+9*(1-z)**2)-4*(1-3*z)**2
    require(residual(21926201) < 0 < residual(21926202), 'simplex bracket')


def entries():
    blocks, values, bars, large = [], [], [], []
    labels = dict(even='Even grid', random='Gaussian', deleted='Deleted grid', optimized='Optimized')
    with (HERE/'examples.csv').open(encoding='utf-8') as f:
        for row in csv.DictReader(f):
            name = row['input']
            size = name[-1]
            if name.startswith('even') and blocks:
                blocks.append(r'\addlinespace')
            scores = [f"{Decimal(row[k])/Decimal(row['scale']):.8f}"
                      for k in ('old_lo', 'initial_lo', 'new_lo')]
            blocks.append(' & '.join([size, labels[name[:-1]], *scores, row['leaves']])+r'\\')
    with (HERE/'large.csv').open(encoding='utf-8') as f:
        rows = list(csv.DictReader(f))
        require([row['input'] for row in rows] ==
                ['even6', 'random6', 'deleted6', 'optimized6'], 'large inputs')
        require(sum(int(row['leaves']) for row in rows) == 57183, 'large leaf count')
        for row in rows:
            require(int(row['scale']) == 10**6 and
                    int(row['including_hi']) == int(row['new_lo'])+2, 'scale or upper bound')
            scores = [f"{Decimal(row[k])/Decimal(row['scale']):.6f}"
                      for k in ('old_lo', 'initial_lo', 'new_lo')]
            large.append(' & '.join([labels[row['input'][:-1]], *scores, row['leaves']])+r'\\')
    with (HERE/'noise.csv').open(encoding='utf-8') as f:
        data = list(csv.DictReader(f))
    for i, row in enumerate(r for r in data if r['design'] == 'joint'):
        level = row['sigma']
        y = [r for r in data if r['sigma'] == level]
        require([r['design'] for r in y] ==
                ['original', 'including', 'joint', 'harmonic', 'optimized'], 'legend')
        means = [f"{Decimal(r['mse_over_sigma2']):.4f}" for r in y]
        values.append(' & '.join([level, *means])+r'\\')
        diff, se = Decimal(row['change_from_original']), Decimal(row['paired_se'])
        bars.append(f'   {4.4-.55*i:.2f}/{level}/{diff:.9f}/{se:.9f}/{diff:.4f}/{se:.4f}')
    return dict(BLOCKS='\n'.join(blocks), LARGE='\n'.join(large),
                LOSS='\n'.join(values), BARS=',\n'.join(bars))


def check(file):
    from check_aim import verify_aim
    from verify import read
    cap = read(HERE/'aimed.json')
    require(cap['fixed'] == read(HERE/'certificates/random4.json.gz')['fixed'] and
            Fraction(*cap['level']) == Fraction('0.058716246') and
            Fraction(*cap['risk']) == Fraction(2, 3), 'pointing example')
    require(verify_aim(cap) == (Fraction('0.0339325'), Fraction('0.0339328'), 4),
            'pointing interval')
    simplex()
    article = file.read_text(encoding='utf-8')
    for label, part in entries().items():
        require(article.count(part) == 1, label+' differs from the checked data')
    print('Three tables, eight pairs of bars, pointing and simplex intervals agree.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('article', type=Path, nargs='?', default=HERE.parent/'completion.tex')
    check(parser.parse_args().article)
