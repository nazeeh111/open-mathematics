"""Finite induction for trivalent trees with even polygonal nodes.

A string is a matching on exposed connections. The letter e (and f in
the final circular join) records a path end located at a marker. Upper-
case L,U,R inside words indicate the omitted connection of a patch with
no terminal. Lower-case l,u,r,a,b are the five states with a terminal.
"""
from collections import Counter, deque
from functools import cache
from itertools import product

# One of these words is promised for a patch of the indicated kind.
# P, W, E, B: no marks, through mark, end, both a through mark and an end.
# X, Y, Z: one, two, three positions among which one end can be chosen.
WORDS = {
    'P': ('LUR',),
    'W': ('LU', 'LR', 'UR'),
    'E': ('ura', 'lub', 'lrab'),
    'B': ('lu', 'ur', 'ua', 'ra', 'lb', 'ub', 'ab'),
    'X': ('URura', 'LRlrab', 'LUluab'),
    'Y': ('Rluab', 'URurab', 'Ulrab', 'LRlrab', 'Lurab', 'LUluab', 'LURuab'),
    'Z': ('lu', 'ur', 'ua', 'ra', 'lb', 'ub', 'ab'),
}
VISITS = dict(L='UR', U='LR', R='LU', l='Le', u='Ue', r='Re', a='LeUR', b='LURe')
FLIP = dict(zip('LURlurab', 'RULrulab'))


def normalize(s):
    return ''.join(sorted(''.join(sorted(s[i:i+2])) for i in range(0, len(s), 2)))


INVERSE = {normalize(v): k for k, v in VISITS.items()}


def sub(s, source, target):
    return s.translate(str.maketrans(source, target))


@cache
def splice(s, exposed):
    """Equal internal labels are joined. Reject dangling or closed paths."""
    pairs = [s[i:i+2] for i in range(0, len(s), 2)]
    for x in set(s):
        if s.count(x) != (1 if x in exposed else 2):
            return None
    for x in sorted(set(s) - set(exposed)):
        incident = [p for p in pairs if x in p]
        if len(incident) != 2:
            return None
        a, b = incident
        pairs.remove(a)
        pairs.remove(b)
        edge = a.replace(x, '') + b.replace(x, '')
        if edge[0] == edge[1]:
            return None
        pairs.append(edge)
    return normalize(''.join(pairs)) or None


def kind(x, y):
    if 'P' in (x, y):
        return y if x == 'P' else x
    return {'EW': 'B', 'XX': 'Y', 'XY': 'Z'}.get(''.join(sorted(x+y)))


def enough(key, supported):
    assert any(set(row) <= set(supported) for row in WORDS[key]), (key, supported)


def vertex(a, b):
    # L and R survive on the outside. The parent has ports i,j,U.
    x = sub(VISITS[a], 'LUR', 'Lic')
    y = sub(VISITS[b], 'LUR', 'cjR')
    return {INVERSE[out] for t in ('ij', 'iU', 'jU')
            if (out := splice(x + y + t, 'LURe')) in INVERSE}


def binary():
    counts = Counter()
    for x, y in product(WORDS, repeat=2):
        z = kind(x, y)
        if not z:
            continue
        for u, v in product(WORDS[x], WORDS[y]):
            out = set()
            for a, b in product(u, v):
                out.update(vertex(a, b))
            enough(z, out)
            counts[z] += 1
    for pair in ('EE', 'EB', 'WW', 'BY', 'YZ'):
        x, y = pair
        for u, v in product(WORDS[x], WORDS[y]):
            assert any(FLIP[a] in v for a in u), (pair, u, v)
    for row in WORDS['X'] + WORDS['Y']:
        assert 'a' in row and set(row) & {'l', 'u'}
    for c, d in (('LUR', 'P'), ('UR', 'W'), ('LU', 'W'), ('ura', 'E'),
                 ('lub', 'E'), ('ra', 'B'), ('lb', 'B'), ('URura', 'X')):
        enough(d, c)
    print('binary joins', sum(counts.values()), 'by kind', dict(sorted(counts.items())))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    binary()
