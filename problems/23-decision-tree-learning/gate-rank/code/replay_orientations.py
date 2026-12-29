"""Check a complete enumeration or combine consecutive seven-bit parts."""
from argparse import ArgumentParser
from json import loads
from pathlib import Path
from subprocess import check_call, check_output
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def parse(buf):
    rows = [loads(line) for line in buf.splitlines()]
    if [d['bits'] for d in rows] != list(range(1, 8)):
        raise ValueError('one row per dimension required')
    return rows


def verify(parts):
    full = parse((HERE / 'evidence/orientation_census.jsonl').read_bytes())
    wanted = full[-1]
    columns = set(wanted)-{'bits', 'start', 'stop'}
    total = dict.fromkeys(columns, 0)
    index = 0
    for buf in parts:
        rows = parse(buf)
        rec = rows[-1]
        if rows[:-1] != full[:-1] or set(rec) != set(wanted):
            raise ValueError('lower dimensions or keys changed')
        if index != rec['start'] or not index < rec['stop']:
            raise ValueError('missing, duplicated or unordered interval')
        index = rec['stop']
        for key in total:
            total[key] += rec[key]
    if index != wanted['stop'] or any(total[k] != wanted[k] for k in columns):
        raise ValueError('incomplete interval or changed total')
    print('Verified minimal mixed restrictions through seven bits in', len(parts), 'part(s)')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', default='c++')
    parser.add_argument('--from-parts', nargs='+', type=Path)
    args = parser.parse_args()
    if args.from_parts:
        verify([p.read_bytes() for p in args.from_parts])
    else:
        with TemporaryDirectory() as folder:
            out = str(Path(folder) / 'orientation_census')
            check_call([args.compiler, '-O3', '-std=c++17',
                        str(HERE / 'orientation_census.cpp'), '-o', out])
            verify([check_output([out])])
