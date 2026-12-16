"""Rebuild or check all records. Run from this directory with assertions enabled."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import os
from subprocess import check_output, run
from tempfile import TemporaryDirectory
from cases import blocks, complete, filters, final, forced, triples

HERE = Path(__file__).resolve().parent
N = 170
RECORDS = HERE / 'records'


def build(where):
    for f in ('channel', 'magnitude', 'signs'):
        run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-Wall', '-Wextra',
             HERE / (f+'.cpp'), '-o', where / f], check=True)


def strings(rows):
    return ''.join(' '.join(map(str, row))+'\n' for row in rows)


def verify(args, where):
    def stage(file, program, rows, cap=None):
        path = RECORDS / (file+'.txt')
        if args.rerun or args.make:
            print("Running", file, flush=True)
            out = check_output([where / program, str(N), *([] if cap is None else [str(cap)])],
                               input=strings(rows).encode('ascii'))
            if args.make:
                path.write_bytes(out)
            assert path.read_bytes() == out, file
        return [x.split() for x in path.read_text().splitlines()]

    f = filters()
    masks = blocks(N)
    assert len(masks) == 85
    table = stage('channel', 'channel', [(k, *v) for k, v in f.items()])
    done = {}
    hits = Counter()
    for tag, label, x, *tail in table:
        assert label in f
        if tag == 'hit':
            s, word = tail
            assert int(x) > 0 and int(s) > 0
            assert len(word) == N and complete(word[:N//2]) == word
            masks.add(word[:N//2])
            hits[label] += 1
        else:
            assert tag == 'done' and label not in done and len(tail) == 1
            assert int(tail[0]) == hits[label]
            done[label] = int(x)
    assert done.keys() == f.keys()
    for family in ('P', 'E'):
        print(family, sum(t for k, t in done.items() if k.startswith(family)), "nodes",
              sum(t for k, t in hits.items() if k.startswith(family)), "hits")

    def check(file, program, rows, limit):
        done, defer = set(), set()
        nn, found, largest = 0, 0, 0
        options = {(a, b) for a in (-2, 2) for b in (-1, 1)} if program == 'signs' else {()}
        needed = {key + choice for key in rows for choice in options}
        for tag, s, a, g, *tail in stage(file, program, rows, limit):
            key = tuple(map(int, (s, a, g)))
            if tag == 'hit':
                assert len(tail) == 1 and len(tail[0]) == N//2
                masks.add(tail[0])
                found += 1
                continue
            opt = tuple(map(int, tail[:-1]))
            k = key + opt
            assert k in needed and k not in done and tag in ('defer', 'done')
            done.add(k)
            ct = int(tail[-1])
            if tag == 'defer':
                defer.add(key)
            else:
                assert ct <= limit
            nn += ct
            largest = max(largest, ct)
        assert done == needed
        print(file, len(rows), "triples", nn, "nodes", found, "hits",
              len(defer), "deferred triples", largest, "maximum visit count")
        return sorted(defer)

    raw = triples(N)
    todo = [case for case in raw if forced(*case)]
    print(len(raw), "triples before the initial check", len(todo), "retained")
    assert (len(raw), len(todo)) == (92428, 33347)
    more = check('initial', 'magnitude', todo, 1000)
    rest = check('ordered', 'signs', more, 250000)
    left = check('last', 'magnitude', rest, 100000)
    assert not left, left
    results = [final(N, word) for word in sorted(masks)]
    print(len(results), "distinct selectors", dict(Counter(r[2] for r in results)))
    for row in results:
        if row[2] not in ('nonunit', 'identity'):
            print(*row)
        assert row[2] in ('nonunit', 'identity', 'parity', 'mod8', 'exact')
    for file, rows in [
            ('selectors.tsv', results),
            ('filters.tsv', [(k, *v) for k, v in f.items()])]:
        obj = RECORDS / file
        data = ''.join('\t'.join(map(str, row))+'\n' for row in rows)
        if args.make:
            obj.write_text(data)
        assert obj.read_text() == data, file


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rerun', action='store_true',
                        help='compile and replay all native searches')
    parser.add_argument('--make', action='store_true',
                        help='generate the records in a new directory')
    parser.add_argument('--build-dir', type=Path,
                        help='keep executables in a dedicated empty directory')
    opts = parser.parse_args()
    if opts.make and any(RECORDS.iterdir()):
        raise SystemExit('For --make start with empty records/')
    if opts.build_dir is not None:
        if not (opts.rerun or opts.make):
            parser.error('--build-dir requires --make or --rerun')
        opts.build_dir.mkdir(parents=True, exist_ok=True)
        if any(opts.build_dir.iterdir()):
            raise SystemExit('Supply an empty build directory')
        wd = opts.build_dir.resolve()
        build(wd)
        verify(opts, wd)
    elif opts.rerun or opts.make:
        with TemporaryDirectory() as d:
            wd = Path(d)
            build(wd)
            verify(opts, wd)
    else:
        verify(opts, None)
