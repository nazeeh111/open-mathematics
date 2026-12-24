"""Compile and replay the six-bit census or verify saved row shards."""
from argparse import ArgumentParser
from json import loads
from pathlib import Path
from subprocess import check_call, check_output
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
EXPECTED = (HERE / 'evidence' / 'census.jsonl').read_bytes()


def rows(blob):
    out = list(map(loads, blob.splitlines()))
    if len(out) != 6:
        raise ValueError('incomplete run')
    return out


def verify(pieces):
    expected = rows(EXPECTED)
    complete = expected[-1]
    parts = [rows(p) for p in pieces]
    if any(part[:-1] != expected[:-1] for part in parts):
        raise ValueError('different smaller dimensions')
    chunks = sorted((part[-1] for part in parts), key=lambda x: x['start'])
    end = 0
    for x in chunks:
        if x.keys() != complete.keys() or x['n'] != 6:
            raise ValueError('unexpected report shape')
        if x['start'] != end or x['stop'] <= end:
            raise ValueError('gap, overlap or empty shard')
        end = x['stop']
    if end != complete['stop']:
        raise ValueError('missing rows at the end')
    for column in complete.keys() - {'start', 'stop', 'n'}:
        aggregate = max if column == 'max_excess' else sum
        if aggregate(x[column] for x in chunks) != complete[column]:
            raise ValueError('different total for ' + column)
    print('Verified', complete['tables'], 'six-bit tables in', len(chunks), 'part(s)')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', default='c++')
    parser.add_argument('--from-parts', nargs='+', type=Path)
    args = parser.parse_args()
    if args.from_parts:
        verify([p.read_bytes() for p in args.from_parts])
    else:
        with TemporaryDirectory() as work:
            binary = str(Path(work) / 'census')
            check_call([args.compiler, '-O3', '-std=c++17', str(HERE / 'census.cpp'), '-o', binary])
            verify([check_output([binary])])
