"""Replay records from forest.cc by tracing pairs of letter labels.

The Python code handles inputs, both leaf operations and both final
tests. It specifies every binary operation, including its effect on
individual matchings. The independent subset checks for products of
records run in products.cc. No search for a fixed point occurs here.
"""

from collections import Counter, defaultdict
from functools import cache
from pathlib import Path
import subprocess
import sys

from words import INVERSE, VISITS, WORDS, enough, kind, normalize, splice, sub


def canonical(p):
    if not p:
        return None
    q = normalize(p)
    if 'f' in q:
        if 'e' not in q:
            raise ValueError(q)
        if len(q) > 2 and 'ef' in [q[i:i+2] for i in range(0, len(q), 2)]:
            return None
        q = min(q, normalize(sub(q, 'ef', 'fe')))
    return q


def usable(paths):
    return frozenset(z for p in paths if (z := canonical(p)))


@cache
def column(word):
    return usable(splice(VISITS[w]+a, 'LRxye')
                  for a in ('xU', 'Uy', 'xy') for w in word)


@cache
def pair(s, t, fork, capacity):
    if sum(c in 'ef' for c in s+t) > capacity:
        return frozenset()
    if 'e' in s and 'e' in t:
        t = t.replace('e', 'f')
    a = sub(s, 'Ryd', 'ijm')
    b = sub(t, 'Lxd', 'ijn')
    options = ('mn', 'md', 'nd') if fork else ('',)
    return usable(splice(a+b+v, 'LRxydef') for v in options)


@cache
def after(p):
    return usable(splice(sub(p, 'y', 'i') + t, 'LRxydef')
                  for t in ('iy', 'id', 'dy'))


@cache
def before(p):
    return usable(splice(sub(p, 'x', 'i') + t, 'LRxyef')
                  for t in ('ix', 'id', 'dx'))


def restore_root(states):
    return {INVERSE[p] for t in states for v in ('xy', 'xU', 'yU')
            if (p := splice(t+v, 'LURe')) in INVERSE}


def restore_circle(states):
    for w in WORDS['X']:
        assert any(splice(sub(t, 'Ry', 'Lx'), 'ef') == 'ef'
                   for a in states for b in column(w) for t in pair(a, b, False, 2))


def decode(line, central):
    mode, raw, shape, arms, *row = line.split()
    assert int(mode) == central
    label = int(raw) if central else 'PWEBXYZ'[int(raw)]
    if central:
        assert 0 <= label <= 4
    shape, arms = int(shape), int(arms)
    assert 0 <= arms <= 2
    if shape == 4:
        length = 'leaf'
    elif shape >= 5:
        a, b = divmod(shape-5, 2)
        assert a in (0, 1)
        length = (a, b)
    else:
        length = {1: 'one', 2: 'even', 3: 'odd'}[shape]
    assert row and all(canonical(p) for p in row)
    for p in row:
        assert len(p) % 2 == 0 and len(p) == len(set(p))
        assert set(p) <= set('LRxy'+('d' if is_open(length) else '')
                             + ('ef' if central else 'e'))
    return (label, length, arms), usable(row)


def is_open(form):
    return isinstance(form, tuple) or form == 'leaf'


def ends(form):
    return (0, 0) if form == 'leaf' else form


def check(lines, central, products):
    names = {0: 'P', 1: 'X'} if central else {k: k for k in WORDS}
    rows = defaultdict(list)
    count = Counter()
    for line in lines:
        key, record = decode(line, central)
        rows[key].append(record)
        count['open' if is_open(key[1]) else 'finished'] += 1

    def demand(key, record):
        assert key in rows and any(z <= record for z in rows[key]), (key, record)

    for label, name in names.items():
        for word in WORDS[name]:
            demand((label, 'one', 1), column(word))
            count['initial'] += 1
    plain = 0 if central else 'P'
    demand((plain, 'leaf', 0), usable(q+w for q in ('xy', 'xd', 'yd')
                                       for w in ('', 'LR')))
    count['initial'] += 1
    for (k, shape, arms), family in rows.items():
        for s in family:
            if not is_open(shape):
                a = int(shape != 'even')
                demand((k, (a, 0), arms), frozenset().union(*(after(p) for p in s)))
                count['append'] += 1
                if shape == 'odd' and arms == 2:
                    if not central:
                        enough(k, restore_root(s))
                        count['closures'] += 1
                    elif k == 4:
                        restore_circle(s)
                        count['closures'] += 1
            elif shape != 'leaf' and shape[0] == 0:
                new = 'odd' if shape[1] else 'even'
                demand((k, new, arms), frozenset().union(*(before(p) for p in s)))
                count['enclose'] += 1

    # Supply the subset checker with the complete multiplication tables.
    # A product may include states not appearing in the input certificate.
    # Only those in the certificate can witness a successful comparison.
    states = sorted({p for family in rows.values() for s in family for p in s})
    assert 0 < len(states) <= 128
    numbers = {p: i for i, p in enumerate(states)}

    def put(state_set):
        m = sum(1 << numbers[p] for p in state_set if p in numbers)
        print(m >> 64, m % (1 << 64), file=products)

    ids = {k: i for i, k in enumerate(rows)}
    print(len(states), len(ids), file=products)
    for fork in (False, True):
        for s in states:
            for t in states:
                put(pair(s, t, fork, 2 if central else 1))
    for family in rows.values():
        print(len(family), file=products)
        for s in family:
            put(s)

    for x in rows:
        k, i, h = x
        for y in rows:
            l, j, g = y
            if is_open(i) != is_open(j):
                continue
            m = k+l if central else kind(k, l)
            if m is None or (central and m > 4):
                continue
            if is_open(i):
                a, b = ends(i)
                c, d = ends(j)
                if b == c:
                    continue
                shape = (1-a, 1-d)
                op = 'forks'
            else:
                shape = 'odd' if (i == 'even') != (j == 'even') else 'even'
                op = 'concat'
            target = (m, shape, min(h+g, 2))
            assert target in ids
            count[op] += len(rows[x]) * len(rows[y])
            print(ids[x], ids[y], ids[target], int(is_open(i)), file=products)
    print(-1, count['concat'], count['forks'], file=products)
    return dict(sorted(count.items()))


def main(filename, binary):
    data = Path(filename).read_text().splitlines()
    assert all(line and line.split()[0] in ('0', '1') for line in data)
    for mode in (0, 1):
        lines = (s for s in data if int(s.split()[0]) == mode)
        with subprocess.Popen([str(Path(binary).resolve())],
                              stdin=subprocess.PIPE, text=True) as proc:
            with proc.stdin:
                counts = check(lines, mode, proc.stdin)
            assert proc.wait() == 0
        print(('rooted', 'central')[mode], counts, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main(*sys.argv[1:])
