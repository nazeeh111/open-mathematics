"""Verify the finite inclusions in Changing centers (Python 3.10+, standard library).

A word is a matching. For instance 0213 denotes distinct paths 02 and 13.
Ordering inside pairs and between pairs is irrelevant. We store the canonical
word. A table is a frozenset of words. Letter strings in join() relabel a
boundary in local port order. Shared letters denote internal interfaces.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product


def table(s):
    return frozenset(s.split())


def normalize(w):
    return ''.join(sorted(''.join(sorted(w[i:i+2])) for i in range(0, len(w), 2)))


def pairs(n):
    return frozenset(a+b for a, b in combinations('0123456789'[:n], 2))


TRI = pairs(3)
SQUARE = pairs(4) | table('0123 0312')   # cyclic order 0,1,2,3
X = (table('01 23 0123') | {''}, table('02 03 12 13 0123'),
     pairs(4) | table('0123 0213'))      # cyclic order 0,2,3,1
ALL = pairs(5) | table('0123 0124 0134 0213 0214 0234 0324 0413 1234 1324')
assert len(ALL) == 20
TYPES = 'LWQPpRrSTtV'
Y = {'L': table('23 24 34 0123 0124 0134')}
for name, omitted in zip(TYPES[1:], (
        '01 0213 0214 0413 23 24 34', '0213 04 14 23', '02 14', '04 13',
        '03 14', '04 12', '23', '24', '34', '01')):
    Y[name] = ALL - table(omitted)


@lru_cache(50000)
def stitch(a, b, out, w, z):
    """Each used seam must have degree two. Trace from the boundary
    and reject any unused component of the occupied graph."""
    adj = defaultdict(list)
    for labels, word in ((a, w), (b, z)):
        for i in range(0, len(word), 2):
            x, y = labels[int(word[i])], labels[int(word[i+1])]
            adj[x].append(y)
            adj[y].append(x)
    if any(len(ns) != (1 if v in out else 2) for v, ns in adj.items()):
        return None
    pending = set(adj)
    result = ''
    for j, v in enumerate(out):
        if v not in pending:
            continue
        pending.remove(v)
        u = adj[v][0]
        while u not in out:
            pending.remove(u)
            x, y = adj[u]
            v, u = u, (x if v == y else y)
        pending.remove(u)
        result += str(j) + str(out.index(u))
    return None if pending else result


@lru_cache(30000)
def merge(out, a, P, b, Q):
    assert len(a) == len(set(a)) and len(b) == len(set(b))
    assert len(out) <= 10 and len(set(out)) == len(out)
    assert set(out) == set(a) ^ set(b)
    return frozenset(v for w in P for z in Q
                     if (v := stitch(a, b, out, w, z)) is not None)


def join(out, *parts):
    a, P = parts[0]
    for i, (b, Q) in enumerate(parts[1:], 2):
        c = out if i == len(parts) else ''.join(v for v in a+b if (v in a) != (v in b))
        P = merge(c, a, P, b, Q)
        a = c
    assert a == out
    return P


def width(i):
    return 0 if i == 'L' else 1 if i == 'W' else 2


def triangle_outputs():
    """The ordinary two-layer rules. The second wheel applies at a
    parent when the child supplies the indicated auxiliary."""
    for i, j in product((1, 2), repeat=2):
        result = join('ABCD', ('AUCV', X[i]), ('UBVD', X[j]))
        assert result == X[2] or i == j == 1
    for k, i in product(range(3), TYPES):
        if k + width(i):
            result = join('ABCD', ('AULV', X[k]), ('UBVDR', Y[i]), ('LRC', TRI))
            assert X[min(2, k+width(i))] <= result
    for i, k, j in product(TYPES, range(3), TYPES):
        w = min(2, width(i)+k+width(j))
        if not w:
            continue
        result = join('ABCDH', ('AUCVr', Y[i]), ('UuVv', X[k]),
                      ('uBvDs', Y[j]), ('rsH', TRI))
        if i == j == 'L' and k == 1:
            result |= join('ABCDH', ('aDCH', X[2]), ('ABa', TRI))
        if not k and (i == 'L' and j in 'QP' or j == 'L' and i in 'Qp'):
            result = ALL
        left = i == 'L' and join('ABCDH', ('AKJQ', X[k]),
                                  ('KBQDW', Y[j]), ('CJHW', X[2])) == ALL
        # Reflect the right-hand child by switching 0,1 and 2,3.
        mirrored = frozenset(normalize(t.translate(str.maketrans('01234', '10324')))
                             for t in Y[i])
        right = j == 'L' and join('ABCDH', ('AKJQ', X[k]),
                                   ('KBQDW', mirrored), ('CJHW', X[2])) == ALL
        assert result <= ALL
        candidates = {t for t in TYPES if width(t) == w and Y[t] <= result
                      and (t not in 'QP' or left) and (t not in 'Qp' or right)}
        if (i, k, j) != ('L', 2, 'L'):
            candidates.discard('Q')
        assert candidates, (i, k, j)
    print('Ordinary rules: 4 splits, 32 closings, 362 triangular products')


@lru_cache(None)
def strip(i, k):
    return join('ABCDF', ('AUCVF', Y[i]), ('UBVD', X[k]))


@lru_cache(None)
def section(k, i, l):
    return join('ABCDF', ('AUCV', X[k]), ('UBVDF', strip(i, l)))


@lru_cache(None)
def double(i, k, j, l):
    return join('ABCDEF', ('AUCVE', strip(i, k)), ('UBVDF', strip(j, l)))


@lru_cache(None)
def pinned(i):
    return join('ABCDEFH', ('ABCDU', Y[i]), ('EFUH', SQUARE))


def deep_outputs():
    """The three lower rim stations are indexed i, j, h. Their common
    opening is a full square. The fourth side of the square is H."""
    stats = Counter()
    reduced = Counter()
    for i, j, h in product(TYPES, repeat=3):
        for k, l in product(range(3), repeat=2):
            if i == j == 'L' and not k or j == h == 'L' and not l:
                continue
            # Leave the final X on the second strip, before the pinned part.
            result = join('ABCDH', ('AUCVxy', double(i, k, j, l)),
                          ('UBVDxyH', pinned(h)))
            w = min(2, width(i)+k+width(j)+l+width(h))
            tag = 'W' if w == 1 else 'V'
            assert w > 0 and Y[tag] <= result <= ALL
            stats[len(result)] += 1
            if (all(t in 'LWQPpRr' for t in (i, j, h)) or
                    i == h == 'L' and k == l == 0 and j in 'STtV'):
                reduced[len(result)] += 1
    assert stats == Counter({20: 11911, 19: 2, 13: 1})
    assert reduced == Counter({20: 3047, 19: 2, 13: 1})
    print('Square products:', sum(stats.values()), dict(stats),
          'reduced alphabet:', sum(reduced.values()))

def gap(a, b, tag):
    return [(a+tag+b, TRI)] if tag else []


def weight(i):
    # Only L,W,Q have mandatory exact widths. A value of four for
    # any other record cannot exclude a genuine opening.
    return width(i) if i in 'LWQ' else 4


def openings():
    checks = Counter()
    for k, l, i in product(range(3), range(3), TYPES):
        P = section(k, i, l)
        w = k+l+weight(i)
        if w+1 >= 4:
            assert join('CEDF', ('ABCDF', P), ('ABE', TRI)) == SQUARE
            checks[4, 2] += 1
        if w >= 4:
            assert join('CDF', ('ABCDF', P), ('AB', frozenset(('', '01')))) == TRI
            checks[3, 1] += 1
        if not k+width(i):
            continue
        for j, m in product(TYPES, range(3)):
            if not m+width(j) or not width(i)+l+width(j):
                continue
            if w+weight(j)+m >= 4:
                assert join('CEFD', ('AXCUE', P), ('XAUDF', strip(j, m))) == SQUARE
                checks[4, 1] += 1

    # Group pairs of stations by table and boundary conditions.
    halves = defaultdict(list)
    for i, j in product(TYPES, repeat=2):
        for k, l in product(range(3), repeat=2):
            if not width(i)+k+width(j):
                continue
            key = (double(i, k, j, l), i != 'L', j != 'L', l != 0,
                   min(4, weight(i)+k+weight(j)+l))
            halves[key].append((i, k, j, l))
    exceptions = []
    for (P, a, b, c, d), first in halves.items():
        for h, k in product(TYPES, range(3)):
            if not (b or c or h != 'L') or not (h != 'L' or k or a):
                continue
            if d+weight(h)+k < 4:
                continue
            assert join('EFG', ('ABCDEF', P), ('BADCG', strip(h, k))) == TRI
            checks[3, 0] += 1
        for (Q, e, f, g, w), second in halves.items():
            if not (b or c or e) or not (f or g or a) or d+w < 4:
                continue
            result = join('EFGH', ('ABCDEF', P), ('BADCGH', Q))
            if result != SQUARE:
                assert SQUARE-result == table('02 13')
                exceptions.extend(product(first, second))
            checks[4, 0] += 1
    assert exceptions == [(('L', 1, 'L', 1), ('L', 1, 'L', 1))]
    print('Opening tests by (sides, green vertices):', dict(sorted(checks.items())))
    print('One nominal exception, the square antiprism, handled by the tree rules')


# When the removed slot is the center, a rooted piece of the red
# polygon has connections in the order L, markers, R, U (stem).
@lru_cache(10000)
def binary(P, Q, x, y, h):
    return join('L'+x+h+y+'RU', ('L'+x+'AS', P), ('STU', TRI),
                (('B' if h else 'A')+y+'RT', Q), *gap('A', 'B', h))


@lru_cache(10000)
def ternary(P, Q, V, x, y, z, h, k):
    return join('L'+x+h+y+k+z+'RU', ('L'+x+'AS', P), ('STVU', SQUARE),
                (('B' if h else 'A')+y+'CT', Q), (('D' if k else 'C')+z+'RV', V),
                *gap('A', 'B', h), *gap('C', 'D', k))


@lru_cache(5000)
def side(P, x, h, left):
    if left:
        return join('L'+h+x+'RU', ('LATU', SQUARE),
                    (('B' if h else 'A')+x+'RT', P), *gap('A', 'B', h))
    return join('L'+x+h+'RU', ('TARU', SQUARE),
                ('L'+x+('B' if h else 'A')+'T', P), *gap('A', 'B', h))


def finish(P, x, h, j, marked):
    return join(x+h+marked+j, ('L'+x+'RU', P),
                (('A' if h else 'R')+marked+('B' if j else 'L')+'U',
                 SQUARE if marked else TRI),
                *gap('R', 'A', h), *gap('B', 'L', j))


def branches_of_tree():
    states = [{TRI}, {SQUARE}, set(), set()]

    def add(n, p):
        if any(q <= p for q in states[n]):
            return
        states[n] = {q for q in states[n] if not p < q} | {p}

    passes = 0
    while True:
        passes += 1
        old = [set(d) for d in states]
        rows = [(n, p) for n in range(4) for p in old[n]]
        for t, P in rows:
            x = 'abc'[:t]
            if t:
                for h, l in product(('', 'h'), (False, True)):
                    if t+len(h) <= 3:
                        add(t+len(h), side(P, x, h, l))
            for r, Q in rows:
                if t+r > 3:
                    continue
                y = 'def'[:r]
                for h in ('', 'h'):
                    w = t+r+len(h)
                    if w > 3:
                        continue
                    if t+r:
                        add(w, binary(P, Q, x, y, h))
                    if not w:
                        continue
                    for s, V in rows:
                        if w+s > 3:
                            continue
                        z = 'ijk'[:s]
                        for k in ('', 'k'):
                            n = w+s+len(k)
                            if n <= 3 and (r or s or k):
                                add(n, ternary(P, Q, V, x, y, z, h, k))
        if states == old:
            break
    counts = tuple(len(d) for d in states)
    assert counts == (1, 1, 9, 168)
    n = 0
    for t, P in rows:
        for h, j, marked in product(('', 'h'), ('', 'j'), ('', 'm')):
            if t+len(h+j+marked) == 4:
                assert finish(P, 'abc'[:t], h, j, marked) == SQUARE
                n += 1
    assert n == 532
    print('Rooted branches:', counts, 'passes:', passes, 'closures:', n)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run Python with assertions enabled')
    triangle_outputs()
    deep_outputs()
    openings()
    branches_of_tree()
