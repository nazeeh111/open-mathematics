"""Compare complete length-130 ordinary and cyclic runs. Write canonical TSV to stdout."""
import argparse
import hashlib
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit_folds import collect, read_product
from run_65 import read_chunk


def read_cyclic_block(path):
    lo = int(path.stem) << 24
    hi = lo + (1 << 24)
    c, _, pairs = read_chunk(path, lo, hi)
    tallies = (c['folds'], c['nonunit'], c['inconsistent'], c['affine'],
               c['lifted'], c['lifted']-c['hits'], c['hits'])
    return (65, lo, hi), pairs, tallies, c['skipped'], c['expanded']


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--product', type=Path, required=True)
    cli.add_argument('--cyclic', type=Path, required=True)
    args = cli.parse_args()
    product = collect(65, args.product.glob('[0-9]*-[0-9]*.jsonl'), read_product)
    cyclic = collect(65, args.cyclic.glob('*.txt'), read_cyclic_block, orbits=True)
    if cyclic != product:
        raise ArithmeticError('the programs disagree on expanded totals or exact oriented pairs')
    counts, pairs = cyclic
    if counts[1] != (1 << 32) - 3*63**5:
        raise ArithmeticError('nonunit count disagrees with independent factorization')
    data = ''.join(f'{i}\t{s:#x}\t{t:#x}\n' for i,s,t in pairs).encode('ascii')
    if data != (args.cyclic / '130-selectors.tsv').read_bytes():
        raise ArithmeticError('canonical TSV differs from checked cyclic checkpoints')
    sys.stdout.buffer.write(data)
    print('raw equivalent totals', counts, 'sha256', hashlib.sha256(data).hexdigest(),file=sys.stderr)


if __name__ == '__main__':
    main()
