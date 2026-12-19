#!/usr/bin/env python3
"""Regenerate the finite calculations for dyadic normalization, with two traversals."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import weighted

ROOT = Path(__file__).resolve().parent
CAT = ROOT.parent/'ternary/pairs.tsv'
REC = ROOT/'records'


def letters(s):
    return [{'0': 0, '+': 1, '-': -1}[c] for c in s]


def lags(a, b, weight):
    for k in range(max(len(a), len(b))):
        assert sum(x*y for c in (a, b) for x, y in zip(c, c[k:])) == (0 if k else weight)


def catalog():
    out = {}
    for i, line in enumerate(CAT.read_text().splitlines()[1:], 1):
        k, length, a, b, signs = line.split()
        assert len(a) == len(b) == int(length) and int(signs) > 0
        out[i] = int(k), letters(a), letters(b)
        lags(*out[i][1:], int(k))
    assert Counter(t[0] for t in out.values()) == {5: 1, 8: 1, 10: 8, 13: 7, 16: 15, 17: 12}
    out.update(enumerate(weighted.additional(), 45))
    return out


def table_input(cat):
    def word(x):
        return ''.join(chr(69+c) for c in x)
    return ['weight length x y'] + [f'{w} {len(x)} {word(x)} {word(y)}'
                                     for w, x, y in cat.values()]


def divide(a, b):
    """Division in F_2[z] using sets of exponents."""
    assert b
    q, r = set(), a.copy()
    while r and max(r) >= max(b):
        h = max(r)-max(b)
        q.add(h)
        r ^= {j+h for j in b}
    return q, r


def direction(a, b):
    def trim(v):
        w = {i for i, x in enumerate(v) if x % 2}
        assert w
        return {i-min(w) for i in w}
    x, y = trim(a), trim(b)
    h, k = x, y
    while k:
        h, k = k, divide(h, k)[1]
    p, zero = divide(x, h)
    q, rem = divide(y, h)
    assert not zero and not rem and q == {max(p)-i for i in p}
    return ''.join(str(int(i in p)) for i in range(max(p)+1))


def returns(cat, table):
    minimum, totals = set(), {}
    count, marked = Counter(), Counter()
    direct = {'1'}
    for k, a, b in cat.values():
        if k in (8, 16):
            for u, v in product([a, a[::-1]], [b, b[::-1]]):
                direct.update([direction(u, v), direction(v, u)])
    assert len(direct) == 25
    changes = set()
    assert len(table) == len(set(table))
    for row in table:
        kind, i, j, e, *data = row.split()
        i, j, e = int(i), int(j), int(e)
        weight, x, y = cat[i]
        assert weight == 16 and j in (0, 1) and e in range(4, 21, 4)
        if j:
            y = y[::-1]
        key = i, j, e
        if kind == 'count':
            c, p, h = map(int, data)
            assert key not in totals and 0 <= h <= p <= c
            totals[key] = c, p, h
            continue
        assert kind == 'row' and len(data) == 3
        flag, first, last = data
        a, b = ([ord(r)-ord('E') for r in z] for z in (first, last))
        assert len(a) == len(b) and (a[0], b[0]) > (0, 0) and (a[-1] or b[-1])
        assert sum(t*t for t in a+b) == e and any(t % 2 for t in a+b) and flag == '1'
        lags(a, b, e)
        coeff = [0]*(len(x)+len(a)-1)
        for k, (u, v) in enumerate(zip(a, b)):
            for r, (f, g) in enumerate(zip(x, y)):
                coeff[k+r] += f*u+g*v
            assert coeff[k] % 4 == 0
            assert any(z % 4 for z in coeff) == (k+1 < len(a))
        count[key] += 1
        if e <= 8:
            minimum.add((i, j))
        if e == 20 and i not in (26, 46, 47):
            # The other entry of the first column is a reversal of the second row entry.
            changes.add(direction(a, b[::-1]))
            marked[i, j] += 1
    assert len(totals) == 240 and minimum == set(product((26, 46, 47), (0, 1)))
    for key, (c, p, h) in totals.items():
        assert count[key] == h
        if key[2] <= 8:
            assert c == p == h
    tab = [tuple(sum(t[i] for key, t in totals.items() if key[2] == w)
                 for i in range(3)) for w in range(4, 21, 4)]
    assert tab == [(0, 0, 0), (12, 12, 12), (856, 856, 0),
                   (18548, 18452, 388), (405544, 405544, 484)]
    assert sum(marked.values()) == 196
    assert len(changes) == 65
    changes |= {x[::-1] for x in changes}
    words = changes | direct
    assert len(words) == 77 and all(x[::-1] in words for x in words)
    assert all((x == '1' or len(x) >= 4) and x.count('1') in (1, 3, 5, 7, 9)
               for x in words)
    print('First returns by energy 4,8,12,16,20', tab, flush=True)
    print('Direction lists', len(direct), len(changes), len(words), flush=True)
    return [w+' '+str(int(w in direct)) for w in sorted(words, key=lambda a:
            (a not in direct, len(a), a))]


def parity(a, b):
    return ''.join(str((x+y) % 2) for x, y in zip(a, b))


def sample(cat, m, step, s, swap=False, rev=False):
    """Produce an honest binary pair, check every lag and reconstruct its split."""
    n = 2*m
    _, u, v = cat[1 if m == 5 else 12]
    if swap:
        u, v = v, u
    if rev:
        v = v[::-1]
    a, b = [0]*n, [0]*n
    for j, (p, q) in enumerate(zip(u, v)):
        a[j*step], b[s+j*step] = p, q
    lags(a, b, m)
    c = [x+y for x, y in zip(a, b[::-1])]
    d = [x-y for x, y in zip(b, a[::-1])]
    X = [x+y for x, y in zip(c, d)]
    Y = [x-y for x, y in zip(c, d)]
    assert set(X+Y) == {-1, 1}
    lags(X, Y, 2*n)
    C = [(x+y)//2 for x, y in zip(X, Y)]
    D = [(x-y)//2 for x, y in zip(X, Y)]
    assert [x-y for x, y in zip(C, D[::-1])] == [2*x for x in a]
    assert [x+y for x, y in zip(D, C[::-1])] == [2*x for x in b]
    return (parity(a, b), parity(a, b[::-1])), u, v


def examples(cat, m):
    if m == 5:
        return ['1 1'], {sample(cat, m, k, s, k == 3)[0]
                         for k, shifts in [(1, [3, 4]), (3, [1, 2])] for s in shifts}
    masks, a, b = sample(cat, m, 1, 12)
    other = sample(cat, m, 1, 3, rev=True)[0]
    w = ['1', parity(a, b[::-1]).strip('0'), parity(a, b).strip('0')]
    for r in range(-10, 11):
        if not r:
            continue
        zero = [0]*abs(r)
        p, q = a[::-1], b[::-1]
        z = parity(zero+p, q+zero) if r < 0 else parity(p+zero, zero+q)
        if z.count('1') <= 9:
            w.append(z)
    assert len(set(w)) == len(w) == 13
    return [p+' 1' for p in w], {masks, other}


def decode(text):
    hits, end = text[:-1], text[-1].split()
    assert all(x.startswith('hit ') for x in hits) and len(end) % 2 == 0
    stats = dict(zip(end[::2], map(int, end[1::2])))
    assert len(stats)*2 == len(end) and len(hits) == len(set(hits)) == stats['valid']
    return sorted(hits), stats


def check_pair(first, second, m, good=None):
    rows, a = decode(first)
    other, b = decode(second)
    assert rows == other
    for key in ('words', 'scales', 'trials', 'first', 'valid'):
        assert a[key] == b[key]
    masks = {tuple(x.split()[-2:]) for x in rows}
    assert len(masks) == a['distinct']
    if good is not None:
        assert good <= masks and a['valid'] == (4 if m == 5 else 16)
        if m == 13:
            assert len([r for r in rows if tuple(r.split()[-2:]) in good]) == 14
        print('Controls', 2*m, 'binary witnesses', len(good), 'assignments', a['valid'])
        return
    assert m == 85 and a['words'] == 77 and a['scales'] == 3145
    assert a['trials'] == 2374634546 and a['first'] == 1487839
    assert a['checksum'] == a['first'] and a['unit'] == 996658 and a['parity'] == 2
    assert b['tail'] == 1515584 and b['second'] == 1498
    assert a['valid'] == a['distinct'] == 2
    for row in rows:
        _, i, k, j, l, s, t, L, e, u, v = row.split()
        assert [int(z) for z in (i, k, j, l, L, e)] == [0, 1, 0, 1, 166, 83]
        s, t = int(s), int(t)
        assert {s, t} == {1, 2}
        U, V = ({i for i, c in enumerate(w) if c == '1'} for w in (u, v))
        assert len(u) == len(v) == 170 and len(U) == len(V) == 85
        A, B = U & V, {r-s for r in U-V}
        assert (min(A), min(B), max(A), max(B)) == (0, 0, 166, 166)
        R = {166-r for r in B}
        assert V-A == {t+r for r in R}
        assert A ^ R == {83} and len(A)+len(B) == 85
        # A signing would contradict the one-site theorem, after
        # translating b and reversing it in width 167.
    print('Transport', a, b, flush=True)


def main():
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--mode', choices=['saved', 'controls', 'full'], default='full')
    args = parser.parse_args()
    cat = catalog()
    table = (REC/'returns.txt').read_text().splitlines()
    words = returns(cat, table)
    assert words == (REC/'directions.txt').read_text().splitlines()
    with TemporaryDirectory() as temp:
        def executable(file):
            out = Path(temp)/Path(file).stem
            run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-Wall', '-Wextra',
                 '-Werror', str(ROOT/file), '-o', str(out)], check=True)
            return out

        def execute(path, *args, lines=None):
            s = None if lines is None else '\n'.join(lines)+'\n'
            return run([path, *args], check=True, text=True, input=s,
                       stdout=-1).stdout.splitlines()

        if args.mode != 'saved':
            inp = Path(temp)/'catalog.txt'
            inp.write_text('\n'.join(table_input(cat))+'\n')
            if args.mode == 'full':
                weighted.replay(Path(temp))
            for file in ('returns.cpp', 'audit/meet.cc'):
                assert sorted(execute(executable(file), inp)) == table
            programs = [executable(z) for z in ('transport.cpp', 'audit/series.cc')]
            for m in (5, 13):
                choices, good = examples(cat, m)
                check_pair(*(execute(p, str(m), lines=choices) for p in programs), m, good)
        final = [(REC/name).read_text().splitlines() for name in ('transport.txt', 'series.txt')]
        check_pair(*final, 85)
        if args.mode == 'full':
            regenerated = [execute(p, lines=words) for p in programs]
            for x, y in zip(regenerated, final):
                assert decode(x) == decode(y)
            check_pair(*regenerated, 85)
    print('Verified', args.mode)


if __name__ == '__main__':
    main()
