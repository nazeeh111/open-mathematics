"""Check the saved exact covers and final masks, optionally replaying all searches."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
from subprocess import check_output, run
import os
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import golay_support as gs

N = 170
M = N//2
J = 2**N-1
Z = 2**(N-1)
RECORDS = HERE/'records'


def split_possible(path, k):
    # Use one equation for each directed residue and pivot at the highest bit.
    equations = [0]*k
    for i, a in enumerate(path):
        for j, b in enumerate(path):
            if i != j:
                equations[(a-b) % k] ^= (2 << i) ^ (2 << j) ^ 1
    piv = {}
    for row in equations[1:]:
        while row > 1:
            p = row.bit_length()
            if p not in piv:
                piv[p] = row
                break
            row ^= piv[p]
        if row == 1:
            return False
    return True


def lifted(k, p, tile, path):
    occurrences = [((t+x) % k, i < p) for x in path for i, t in enumerate(tile)]
    assert len(occurrences) == M
    choices = [range(a, N, k) for a, _ in occurrences]
    for sites in product(*choices):
        if len({min(a, N-1-a) for a in sites}) != M:
            continue
        s = sum(1 << (a if pos else N-1-a)
                for a, (_, pos) in zip(sites, occurrences))
        if not s & 1:
            s ^= J
        assert s ^ gs.star(s, N) == J
        yield s & ((1 << M)-1)


def check_hit(row):
    k, p, *data = map(int, row[1:-1])
    assert len(data) == 22 and p in (3, 4, 5) and 167 <= k <= 338
    tile, path = data[:5], data[5:]
    assert len(set(tile)) == 5 and len(set(path)) == 17
    assert all(0 <= z < k for z in tile+path)
    assert split_possible(path, k)
    word = row[-1]
    assert len(word) == M and set(word) <= {'0', '1'} and word[0] == '1'
    value = int(word[::-1], 2)
    assert value in lifted(k, p, tile, path)
    return value


def masks(data):
    rows = iter(data.decode('ascii').splitlines())
    seen = set()
    counts = {f: [0]*6 for f in [3, 4, 7, 5]}
    for k in range(167, 339):
        for f in [3, 4, 7, 5]:
            hits = 0
            while True:
                row = next(rows).split()
                if row[0] == 'end':
                    assert len(row) == 9 and list(map(int, row[1:3])) == [k, f]
                    assert int(row[-1]) == hits
                    for i, a in enumerate(map(int, row[3:])):
                        counts[f][i] += a
                    break
                assert row[0] == 'hit' and int(row[1]) == k
                assert int(row[2]) == (4 if f == 7 else f)
                seen.add(check_hit(row))
                hits += 1
    assert next(rows, None) is None
    assert sum(row[-1] for row in counts.values()) == 522 and len(seen) == 299
    for f, row in counts.items():
        print('family', f, *row)
    return sorted(seen)


def terminal(first):
    s = first | (gs.star(first ^ ((1 << M)-1), M) << M)
    assert s & 1 and s ^ gs.star(s, N) == J
    inv = gs.inverse(s, J)
    if inv is None:
        return f'{s:x}', '-', 'nonunit'
    t = gs.remainder(inv << (N-1), J)
    if not t & 1:
        t ^= J
    st = gs.product(s, t)
    assert gs.remainder(st ^ Z, J) == 0
    assert t & 1 and (t ^ gs.star(t, N)) == J
    assert st != gs.product(J, s & t) ^ Z, (hex(s), hex(t))
    return f'{s:x}', f'{t:x}', 'identity'


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rerun', type=Path, metavar='EMPTY_DIRECTORY',
                        help='build covers.cpp and compare every output byte')
    parser.add_argument('--emit', type=Path, help='emit terminal table to a new file')
    args = parser.parse_args()
    records = (RECORDS/'covers.txt').read_bytes()
    if args.rerun:
        out = args.rerun.resolve()
        out.mkdir(parents=True, exist_ok=True)
        if any(out.iterdir()):
            raise ValueError('supply an empty directory')
        run([os.environ.get('CXX', 'c++'), '-O3', '-Wall', '-Wextra', '-std=c++17',
             HERE/'covers.cpp', '-o', out/'covers'], check=True)
        actual = check_output([out/'covers'])
        (out/'covers.txt').write_bytes(actual)
        assert actual == records
        print('Full traversal agrees byte for byte')
    table = [terminal(s) for s in masks(records)]
    result = Counter(row[-1] for row in table)
    print(len(table), dict(result))
    assert result == {'nonunit': 92, 'identity': 207}
    text = ''.join('\t'.join(row)+'\n' for row in table)
    if args.emit:
        with args.emit.open('x') as output:
            output.write(text)
    assert (RECORDS/'masks.tsv').read_text() == text


if __name__ == '__main__':
    main()
