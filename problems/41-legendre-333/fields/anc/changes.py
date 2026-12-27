"""Independent range and sign checks for two radius-five searches."""
from concurrent.futures import ThreadPoolExecutor
from argparse import ArgumentParser
from pathlib import Path
from tempfile import NamedTemporaryFile

from exact import build, cache_root, cosines, digest, output, where

LAST = 1181653
SIZES = (4630, 4616)
PROGRAMS = ('changes', 'check_changes')
PRIMARY = (1572262428, 1224176210, 306377945, 38395290, 3058828, 254155)
PROBES = ((2,), (10, 257), (0, 166, 332), (0, 55, 180, 201), (6, 10, 40, 198, 320))


FILE_DIGESTS = (
    'ebc5a4dc0409168def8109e3b4f380e8e1b84219552947464568ee9d4fe7252d',
    '485497b7d7376063c7636bfdb5ad0b1c66b9c464d201cdfc8ca8a4ddf2ef4438',
)


def total_at_three():
    # Generate from scratch the alternatives hard-coded in the second search.
    possible = set()
    for a in range(-21, 22, 2):
        for b in range(-21, 22, 2):
            c = 1-a-b
            s = a*a+b*b+c*c
            if s <= 446:
                possible.add(s)
    assert sorted(p for p in possible if 446-p in possible) == [
        11, 43, 51, 75, 115, 171, 179, 203, 243, 267, 275, 331, 371, 395, 403, 435]
    # At most 172 negative signs at each stage that could reach a solution.
    assert (25846400-4*172)**2 > 668*10**12
    assert (25847000-6*172)**2 > 668*10**12
    assert 3*(25847000+2000000*5)**2 < 2**63


def validate(rows, index):
    assert len(rows) == SIZES[index]
    left = 0
    counts = [0]*9
    for row in rows:
        assert len(row) == 11 and all(type(v) is int and v >= 0 for v in row)
        a, b, n, *parts = row
        assert a == left < b <= LAST and b-a <= 256
        assert b-a <= n <= 1331*(b-a) and sum(parts[:5]) == n
        assert sum(v << j for j, v in enumerate(parts[:5])) >= parts[5] >= parts[6] >= parts[7] == 0
        counts = [i+j for i, j in zip(counts, row[2:])]
        left = b
    assert left == LAST and tuple(counts[:6]) == PRIMARY
    assert counts[6:] == [945746722, (12742100, 12750085)[index], 0]
    return counts


def flip(word, indices):
    return ''.join(('+' if t == '-' else '-') if j in indices else t for j, t in enumerate(word))


def controls(exe, table, side):
    w = (where/'control.txt').read_text().strip()
    assert len(w) == 333 and set(w) == {'+', '-'} and w.count('+') == 167
    words = [w, flip(w, range(333))]
    tests = [(v, q) for q in PROBES for v in words]
    signs = ''.join(flip(v, q)+'\n' for v, q in tests)
    answers = output([exe, 'control'], table+signs.encode()).decode().splitlines()
    got = []
    r = 0
    for line in answers:
        if line.startswith('hit '):
            got.append(line.split())
            continue
        assert line == 'planted '+str(len(got))
        target, sites = tests[r]
        if side == 0:
            assert sum(v[6:] == [str(len(sites)), *map(str, sites), w] for v in got) == 1
        else:
            assert sum(v[1:] == [str(len(sites)), target] for v in got) == 1
        got.clear()
        r += 1
    assert not got and r == len(tests)
    print(PROGRAMS[side], 'recovered all ten planted words.', flush=True)


def record(dst, data):
    with NamedTemporaryFile(dir=dst.parent, delete=False) as handle:
        handle.write(data)
    Path(handle.name).replace(dst)


def run(cache, k, rows, selection, workers):
    assert workers > 0 and len(set(selection)) == len(selection)
    assert all(0 <= z < len(rows) for z in selection)
    exe = build(cache, PROGRAMS[k])
    trig = cosines()
    controls(exe, trig, k)
    stamp = digest(exe.read_bytes()+trig)
    def expected(z):
        return ('range '+' '.join(map(str, rows[z]))+'\n').encode()
    def marker(z):
        token = digest(stamp.encode()+expected(z))
        return cache/f'changes-{k}-{z}.ok', token.encode()+b'\n'
    todo = []
    for z in selection:
        path, token = marker(z)
        if not path.is_file() or path.read_bytes() != token:
            todo.append(z)
    def batch(indices):
        # A fresh process per group amortizes the orbit construction.
        data = trig+b''.join(('%d %d\n' % tuple(rows[z][:2])).encode() for z in indices)
        raw = output([exe], data)
        first, *rest = raw.splitlines()
        if b'hit ' in raw:
            path = cache/f'candidate-{k}-{indices[0]}.txt'
            record(path, raw)
            raise ValueError('Inspect candidate', path)
        assert first == b'catalogue 1181653'
        for z, line in zip(indices, rest, strict=True):
            assert b' '.join(line.split()[:12])+b'\n' == expected(z), (z, line, expected(z))
            record(*marker(z))
        return indices
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for group in pool.map(batch, (todo[z:z+8] for z in range(0, len(todo), 8))):
            print(PROGRAMS[k], 'matched', *group, flush=True)
    assert all(marker(z)[0].read_bytes() == marker(z)[1] for z in selection)
    print('Confirmed', PROGRAMS[k], len(selection), 'intervals')


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--sample', action='store_true')
    mode.add_argument('--full', action='store_true')
    mode.add_argument('--jobs', type=int, nargs='+')
    parser.add_argument('--side', type=int, choices=(1, 2))
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--cache')
    args = parser.parse_args()
    if args.jobs and args.side is None:
        parser.error('supply --side 1 or --side 2 for a list of interval numbers')
    total_at_three()
    with cache_root(args.cache) as cache:
        for k, name in enumerate(PROGRAMS):
            if args.side and args.side != k+1:
                continue
            path = where/(name+'.txt')
            rows = [list(map(int, line.split())) for line in path.read_text().splitlines()]
            info = validate(rows, k)
            assert digest(path.read_bytes()) == FILE_DIGESTS[k]
            print(name, 'full table', info)
            if args.full:
                use = range(len(rows))
            elif args.sample:
                use = [0, len(rows)//2, len(rows)-1]
            elif args.jobs:
                use = args.jobs
            else:
                continue
            run(cache, k, rows, use, args.workers)


if __name__ == '__main__':
    main()
