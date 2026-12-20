"""Reconcile both period ranges and both algorithms, including negative groups."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import sys

ROOT = Path(__file__).resolve().parent
REC = ROOT/'records'


def python(script, *args):
    run([sys.executable, '-B', script, *args], cwd=ROOT, check=True)


def merged():
    union = {}
    for name, expected in [('masks.tsv', 299), ('lifts.tsv', 872)]:
        group = set()
        for line in (REC/name).read_text('ascii').splitlines():
            first, second, reason = line.split()
            assert first not in group
            group.add(first)
            assert union.setdefault(first, (second, reason)) == (second, reason)
        assert len(group) == expected
    assert len(union) == 1167
    counts = Counter(reason for _,reason in union.values())
    assert counts == {'identity':857, 'nonunit':310}
    print(len(union), 'distinct masks', dict(counts), flush=True)


def compare(long_file, short_file):
    python('audit/compare.py', long_file, REC/'covers.txt', REC/'masks.tsv')
    python('audit/compare_short.py', '--complete', short_file)


def fresh(dest):
    python('replay.py', '--rerun', dest/'long')
    python('collisions.py', '--rerun', dest/'short')
    for name, interval in [('independent', []), ('alternate', ['151', '166'])]:
        binary = dest/name
        run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-Wall',
             '-Wextra', ROOT/'audit'/(name+'.cpp'), '-o', binary], check=True)
        if name == 'alternate':
            run([binary, '--controls'], check=True)
        with (dest/(name+'.txt')).open('xb') as out:
            run([binary, *interval], stdout=out, check=True)
    compare(dest/'independent.txt', dest/'alternate.txt')


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true',
                        help='compile and rerun the four C++17 traversals')
    args = parser.parse_args()
    python('replay.py')
    python('collisions.py')
    compare(REC/'independent.txt', REC/'alternate.txt')
    python('audit/verify.py')
    python('audit/controls.py')
    python('audit/edge_checks.py')
    merged()
    if args.full:
        with TemporaryDirectory() as folder:
            fresh(Path(folder))


if __name__ == '__main__':
    main()
