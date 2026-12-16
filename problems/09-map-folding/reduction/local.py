"""Generate the finite order problems used in the proof. Python 3.10+."""

from dataclasses import dataclass, field
from itertools import combinations, pairwise, product

from blocks import GUARD, masks, offsets


@dataclass
class Case:
    name: str
    n: int = 0
    edges: list = field(default_factory=list)   # triples (lower, upper, page)
    require: list = field(default_factory=list) # chains which must hold
    forbid: list = field(default_factory=list)  # chains which must fail

    def copy(self, word):
        panel = Panel(word, self.n)
        self.n += 3 * panel.width
        self.edges.extend(panel.edges())
        return panel

    def clauses(self):
        """All non-triangle clauses. A literal (a,b) means a is below b."""
        for a, b, _ in self.edges:
            yield ((a, b),)
        for chain in self.require:
            for a, b in pairwise(chain):
                yield ((a, b),)
        for chain in self.forbid:
            yield tuple((b, a) for a, b in pairwise(chain))
        for (a, b, p), (c, d, q) in combinations(self.edges, 2):
            if p == q:
                assert len({a, b, c, d}) == 4
                yield ((c, a), (b, c), (d, b))
                yield ((a, c), (d, a), (b, d))


def directed(a, b, page, forward):
    return (a, b, page) if forward else (b, a, page)


class Panel:
    def __init__(self, word, base):
        self.word = word
        self.h, self.v = masks(word)
        self.width = len(self.v)
        self.start = list(offsets(word))
        self.base = base

    def cell(self, row, col):
        return self.base + row * self.width + col

    def edges(self):
        for c, digit in enumerate(self.h):
            for r in range(3):
                yield directed(self.cell(r, c), self.cell(r, c + 1),
                               c % 2, int(digit) & (1 << r))
        for c, digit in enumerate(self.v):
            for r in range(2):
                yield directed(self.cell(r, c), self.cell(r + 1, c),
                               2 + r, int(digit) & (1 << r))

    def sites(self, index):
        b = self.word[index]
        assert b in 'GgAa'
        for v in (GUARD if b in 'Gg' else (0, 7, 14)):
            r, c = divmod(v, 7)
            yield (2 - r if b in 'ga' else r), self.start[index] + c

    def alone(self, index):
        return [self.cell(*rc) for rc in self.sites(index)]

    def paired(self, other, index, phase):
        """Phase is relative to column zero of these two windows."""
        out = []
        for (r, c), (s, d) in zip(self.sites(index), other.sites(index), strict=True):
            assert r == s and c % 2 == d % 2
            a, b = self.cell(r, c), other.cell(s, d)
            out.extend([a, b] if (r + c + phase) % 2 == 0 else [b, a])
        return out


def stamp_gate(k):
    h = 4 * k - 1
    f = Case(f'gate{k}', h + 1)
    # The prefix through the threshold. Test the hypothesis that all
    # signals precede h. Only the additional comparisons from 0 to local
    # minima are used, all of them present in the reduction.
    for j, sign in enumerate('+--+' * (k - 1) + '+-+'):
        f.edges.append(directed(j, j + 1, j % 2, sign == '+'))
    f.require.extend((0, j) for j in (*range(3, h - 1, 4), h - 1))
    f.require.extend((j, h) for j in range(1, h, 4))
    return f


def two(name, u, v):
    f = Case(name)
    x, y = f.copy(u), f.copy(v)
    # Consequences of the separate single-guard lemma.
    for arm in (x, y):
        for i, b in enumerate(arm.word):
            if b in 'Gg':
                f.require.append(arm.alone(i))
    return f, x, y


def cases():
    yield stamp_gate(2)
    yield stamp_gate(3)

    f = Case('unique')
    x = f.copy('G')
    f.forbid.append(x.alone(0))
    yield f

    # Registration of two arms with a common third arm. Swap the outer
    # arms to eliminate one of the two cases with unequal phases.
    for i, j in ((0, 0), (0, 1), (1, 1)):
        f = Case(f'joint{i}{j}')
        x, y, z = (f.copy('G') for _ in range(3))
        f.require.extend((x.paired(y, 0, i), z.paired(y, 0, j)))
        f.forbid.extend((x.paired(z, 0, 0), x.paired(z, 0, 1)))
        yield f

    for end, c in (('left', 0), ('right', 13)):
        f, x, y = two(end, 'Gg', 'Gg')
        for r in range(3):
            f.edges.append(directed(x.cell(r, c), y.cell(r, c), 1, (r+c) % 2 == 0))
        f.forbid.append(x.paired(y, int(c != 0), 0))
        yield f

    for name, w, source, phase in (('next', 'GgA', 0, 0), ('prev', 'aGg', 2, 1)):
        f, x, y = two(name, w, w)
        f.require.append(x.paired(y, source, phase))
        f.forbid.append(x.paired(y, 1, phase))
        yield f

    for u, v in product('XYZ', repeat=2):
        for forward in (True, False):
            pre, post = ('G', 'gA') if forward else ('aG', 'g')
            name = ('east' if forward else 'west') + u + v
            f, x, y = two(name, pre + u + post, pre + v + post)
            src, dst, phase = (0, 2, 0) if forward else (3, 1, 1)
            f.require.append(x.paired(y, src, phase))
            f.forbid.append(x.paired(y, dst, phase))
            yield f

    f, x, y = two('comparison', 'AXa', 'AYa')
    f.require.extend(x.paired(y, end, 1) for end in (0, 2))
    yield f


def triangle(a, b, c):
    return ((a, b), (b, c), (c, a))


def literal(a, b):
    assert a != b
    if a > b:
        return -literal(b, a)
    return b * (b - 1) // 2 + a + 1


def all_clauses(f):
    yield from f.clauses()
    for a, b, c in combinations(range(f.n), 3):
        yield triangle(a, b, c)
        yield triangle(a, c, b)


def dimacs(f, path, clauses=None):
    if clauses is None:
        m = sum(1 for _ in f.clauses()) + f.n * (f.n - 1) * (f.n - 2) // 3
        clauses = all_clauses(f)
    else:
        m = len(clauses)
    with open(path, 'w', encoding='ascii') as out:
        out.write(f'p cnf {f.n * (f.n - 1) // 2} {m}\n')
        for i, clause in enumerate(clauses, 1):
            out.write(' '.join(str(literal(*x)) for x in clause) + ' 0\n')
        assert i == m
