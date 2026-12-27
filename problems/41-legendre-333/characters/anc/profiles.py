"""Independent reconstruction of the sign-search inputs for the two graph actions.

The 25 normalized length-111 pairs come from the character-margin census.
Only their finite list and the two earlier exclusions are inputs here.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Enable assertions.")

here = Path(__file__).resolve().parent
GOALS = (((-5, 3, 3), (13, -15, 3)), ((-5, -3, 9), (-5, -9, 15)))
COUNTS = (5, 2, 10, 4, 2, 2)


def digest(raw):
    return sha256(raw).hexdigest()


def encode(z):
    return (json.dumps(z, separators=(',', ':'))+'\n').encode()


def project(x, d):
    return tuple(sum(x[i::d]) for i in range(d))


def shift(x, t):
    return x[t:]+x[:t]


def inner(x, s):
    return sum(a*b for a, b in zip(x, shift(x, s)))


def corr(a, b):
    n = len(a)
    assert n == len(b) and sum(a) == sum(b) == 1
    assert all(inner(a, s)+inner(b, s) == 668*(s == 0)-666//n for s in range(n))


def square_action(x, h):
    return tuple(x[(37*(j % 3)+75*(j % 37)*h) % 111] for j in range(111))


def pattern(a, b):
    corr(a, b)
    for j, x in enumerate((a, b)):
        assert len(x) == 111 and all(abs(t) in (1, 3) for t in x)
        assert square_action(x, 10) == x
        assert sorted(x[::37]) == [-3, 1, 3] and x[0] == 1
        assert project(x, 37) == (1,)+tuple(3*(-1)**j*(1 if i in QR else -1) for i in range(1, 37))
    s = GOALS.index((project(a, 3), project(b, 3)))
    tab = 2*s+2*(a[37] == 3)+(b[37] == 3)
    if not s:
        assert a[37] == -3
    orbit = {(square_action(a, u), square_action(b, u)) for u in QR}
    assert len(orbit) == 6 and (a, b) == min(orbit)
    return tab


QR = {i*i % 37 for i in range(1, 37)}


def short_words(t):
    # The two moving classes have equal sums inside each class.
    for a, b, c in product(range(-21, 22, 2), repeat=3):
        if (a % 6, b % 6, c % 6) != (5, 1, 1) or a+b+c != t[0]:
            continue
        yield tuple(x for y in (a, b, c) for x in (y, t[1]//3, t[2]//3))


@lru_cache(None)
def short_pairs(s):
    a, b = GOALS[s]
    w = []
    for x, y in product(short_words(a), short_words(b)):
        if all(inner(x, h)+inner(y, h) == 668*(h == 0)-74 for h in range(5)):
            corr(x, y)
            w.append((x, y))
    assert len(w) == len(set(w)) == 12
    return w


def column(x, t, k):
    return x[(37*t+75*pow(2, k, 37)) % 111]


def blocks(x, v):
    # For the fixed class, append all possible triples of actual signs.
    # At each step we count triples by the running vector of row sums.
    h = Counter({(-1, 1, 1): 1})
    for k in range(12):
        a = column(x, 0, k)
        pairs = [z for z in product((-1, 1), repeat=3) if sum(z) == a]
        nxt = Counter()
        for p, ways in h.items():
            for z in pairs:
                nxt[tuple(i+3*j for i, j in zip(p, z))] += ways
        h = nxt
    s = h[tuple(v[::3])]
    assert s > 0
    n = [sum(abs(column(x, t, k)) == 1 for k in range(12)) for t in (1, 2)]
    assert n[0] > 0 and all(len(set(v[t::3])) == 1 for t in (1, 2))
    return s, 3**(n[0]-1), 3**n[1]


def dimensions(b):
    # Rows of the linear system over F_3, by physical changes of position.
    u = {}
    slots = []
    for t in range(3):
        for k in range(12):
            if abs(column(b, t, k)) != 1:
                continue
            for c in (1, 10, 26):
                i = (37*t+75*c*pow(2, k, 37)) % 111
                u[i] = len(slots)
            slots.append((t, k))
    rows = []
    for t in (0, 1):
        for k in range(6 if not t else 12):
            s = 37*t+75*pow(2, k, 37)
            v = [0]*len(slots)
            for i in range(111):
                j = (i+s) % 111
                if i in u:
                    v[u[i]] -= b[i]*b[j]
                if j in u:
                    v[u[j]] += b[i]*b[j]
            rows.append(v)
    rows.append([column(b, t, k) if t == 0 else 0 for t, k in slots])
    rank = 0
    for j in range(len(slots)-1, -1, -1):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][j] % 3), None)
        if pivot is None:
            continue
        rows[pivot], rows[rank] = rows[rank], rows[pivot]
        v = rows[rank]
        for i in range(rank+1, len(rows)):
            w = rows[i]
            rows[i] = [(v[j]*p-w[j]*q) % 3 for p, q in zip(w, v)]
        rank += 1
    return len(slots), rank


def earlier():
    # The two pairs of short sums already covered in the earlier paper.
    refs = json.loads((here/'previous.json').read_bytes())
    assert [v[0] for v in refs] == ['twisted-lifts', 'graph-signs']
    outputs = set()
    for name, proj, nine in refs:
        normal = []
        for w in nine:
            a, = [shift(tuple(w), j) for j in (0, 3, 6) if w[j] % 6 == 5]
            normal.append(a)
        if name == 'graph-signs':
            proj.reverse()
            normal.reverse()
        p = tuple(map(tuple, proj))
        pattern(*p)
        corr(*normal)
        outputs.add((p, tuple(normal)))
    assert len(outputs) == 2
    return outputs


def rectangles(lists, template):
    cells = []
    for g in (1, 2):
        for j, (q, x, ys, sizes) in enumerate(lists):
            a, b, c = sorted(sizes)
            rate = {28: 15000000000, 29: 7500000000, 30: 2500000000}[template[q][3]]
            n = (c+13121)//13122
            left = 0
            volume = 0
            for k in range(n):
                lo, hi = c*k//n, c*(k+1)//n
                assert left == lo < hi
                left = hi
                pieces = min(a, (a*b*(hi-lo)+rate-1)//rate)
                top = 0
                for i in range(pieces):
                    u, v = a*i//pieces, a*(i+1)//pieces
                    assert top == u < v
                    top = v
                    volume += (v-u)*b*(hi-lo)
                    cells.append([g, j, u, v, lo, hi])
                assert top == a
            assert left == c and volume == a*b*c
    assert len(cells) == 3758
    assert digest(encode(cells)) == '6a93c5bcb6ac4fa02456c47ee6046daccbc5850ca2df6ea53eaf4d8a6917d6ab'
    return cells


def verify():
    prior = earlier()
    t, lists = json.loads((here/'inputs.json').read_bytes())
    assert len(t) == 25 and len(lists) == 174
    table, seen, marked, covered = Counter(), set(), set(), set()
    mass = [0, 0]
    for q, (i, k, swap, n, a, b) in enumerate(t):
        assert swap in (0, 1)
        pair = (tuple(a), tuple(b))[::1-2*swap]
        assert i == pattern(*pair) and k == table[i] and pair not in seen
        seen.add(pair)
        table[i] += 1
        assert dimensions(b) == (n, 19), (q, n, dimensions(b))
        s = int(i >= 2)
        for short in short_pairs(s):
            h = prod(prod(blocks(w, z))*3 for w, z in zip(pair, short))
            mass[s] += h*6*9*(2 if not s else 1)
            if (pair, short) in prior:
                marked.add((pair, short))
            else:
                x, y = short[::1-2*swap]
                covered.add((q, x, y))
    assert tuple(table[i] for i in range(6)) == COUNTS
    assert marked == prior and len(covered) == 298
    assert mass == [1868336890644702433320867096, 2418996090979785643144503732]
    assert mass[0]*4+mass[1]*8 == 26825316290417094878439498240
    labels, keys, groups = set(), set(), 0
    for q, x, ys, sizes in lists:
        assert 0 <= q < len(t) and 1 <= len(ys) <= 2
        assert tuple(sizes) == blocks(t[q][4], x)
        key = (q, tuple(x))
        assert key not in keys
        keys.add(key)
        groups += len({(v[3] % 18, v[6] % 18) for v in ys})
        for y in ys:
            assert (*key, tuple(y)) not in labels
            labels.add((*key, tuple(y)))
    assert labels == covered
    assert sum(prod(lengths) for *_, lengths in lists) == 13624306328376
    cells = rectangles(lists, t)
    assert groups == 274
    print('All inputs', table, len(labels), len(keys), groups, len(cells), flush=True)
    return t, lists, cells


if __name__ == '__main__':
    verify()
