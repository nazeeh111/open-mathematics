"""Boolean functions of three projective quadratic characters over F_1997."""
from math import comb
import argparse
import json

from exact import build, cache_root, cosines, digest, output, where

P = 1997
M = 1998
N = 333


def jobs():
    for i in range(6):
        for j in range(0, M, 100):
            yield i, j, min(j+100, M)


def validate_field():
    assert all(P % p for p in range(2, 45))
    assert pow(2, 998, P) == P-1

    def mul(x, y):
        a, b = x
        c, d = y
        return (a*c+2*b*d) % P, (a*d+b*c) % P

    def power(x, n):
        y = (1, 0)
        while n:
            if n % 2:
                y = mul(x, y)
            x = mul(x, x)
            n //= 2
        return y

    g = 2, 1
    assert power(g, M) == (2, 0)
    w = power(g, 1996*996)
    assert 1996*996 == 6+995*M
    assert power(w, N) == (1, 0)
    assert power(w, 111) != (1, 0) and power(w, 9) != (1, 0)

    seq = [0, 1]
    for i in range(2, 2*M):
        seq.append((4*seq[-1]-2*seq[-2]) % P)
    assert [i for i, x in enumerate(seq) if not x] == [0, M]
    symbols = [0 if i == 0 else 1 if pow(i, 998, P) == 1 else -1 for i in range(P)]
    for k in range(M):
        y = power(g, k)
        for j in range(N):
            assert symbols[y[1]] == (-1)**j * symbols[seq[k+6*j]]
            y = mul(y, w)


def check_table(key, record):
    counts, *rest = record
    assert len(counts) == 12 and len(rest) == 4
    assert counts[8] == sum((128 << j)*counts[j] for j in range(4))
    assert counts[8] >= counts[9] >= counts[10] >= counts[11] == 0
    h = 'range '+' '.join(map(str, (*key, *counts)))+'\n'
    for k in (0, 1):
        v = rest[k]
        assert len(v) == 166 and sum(v) == counts[10]
        assert all(type(t) is int and t >= 0 for t in counts+v)
        raw = (h+' '.join(map(str, v))+'\n').encode()
        assert digest(raw) == rest[k+2]
        yield raw


def summaries(data):
    assert len(data) == 120
    tot = [0]*12
    for key, rec in zip(jobs(), data, strict=True):
        assert len(list(check_table(key, rec))) == 2
        tot = [a+b for a, b in zip(tot, rec[0])]
    for j in range(4):
        cnt = comb(333, j)*comb(1665, 3-j)
        assert cnt == tot[j+4]
        small = (555, 0, 0, 111)[j]
        mirror = (832, 832, 166, 166)[j]
        assert 666*tot[j] == cnt+2*small+333*mirror
    assert sum(tot[:4]) == 1994006
    assert tot[8:] == [405322624, 9232371, 3371563, 0]
    return tot


def run(data, cache, bounds):
    table = cosines()
    assert (12924000-332)**2 > 167*10**12
    assert (25847000-471)**2 > 668*10**12 and 471**2 > 2*333**2
    engines = [build(cache, q) for q in ('lines', 'check_lines')]
    sample = (where/'control.txt').read_bytes().strip()
    assert len(sample) == 333 and sample.count(b'-') == 166 and sample.count(b'+') == 167
    for exe in engines:
        test = output([exe, 'control'], table+sample+b'\n'+b'-'*166+b'+'*167+b'\n')
        assert test == b'0\n1\n'
    ids = list(jobs())
    for n in bounds:
        key = ids[n]
        for i, (prog, expected) in enumerate(zip(engines, check_table(key, data[n]), strict=True)):
            # Check a completed interval before trusting a restart marker.
            token = digest(table+prog.read_bytes()+repr(key).encode()+expected)
            mark = cache/f'lines-{i}-{n}.txt'
            if mark.is_file() and mark.read_text().strip() == token:
                continue
            got = output([prog, *map(str, key)], table)
            if got != expected:
                (cache/f'unexpected-{i}-{n}.txt').write_bytes(got)
                raise ValueError((n, got[:700]))
            mark.write_text(token+'\n')
        print('matched', n, key, data[n][0][8:], flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument('--sample', action='store_true')
    g.add_argument('--full', action='store_true')
    p.add_argument('--cache')
    args = p.parse_args()
    records = json.loads((where/'lines.json').read_bytes())
    validate_field()
    print('Field and counts', summaries(records), flush=True)
    if args.full or args.sample:
        with cache_root(args.cache) as cache:
            run(records, cache, range(120) if args.full else (21, 65, 100))
