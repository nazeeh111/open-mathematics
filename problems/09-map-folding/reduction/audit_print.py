"""Independent check of the printed tables and refutations.

Read the LaTeX source directly and reconstruct the finite restrictions.
Uses no reduction or SAT library. Run next to the paper, or specify its
path with --tex. Based on the independent mathematical review.
"""

import argparse
import gzip
from itertools import pairwise, product
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent


def numbers(s):
    return tuple(map(int, re.findall(r'\d+', s)))


def read_paper(path):
    src = path.read_text(encoding='utf-8')

    def part(label, kind):
        return src.split(r'\label{' + label + '}', 1)[1].split(r'\end{' + kind + '}', 1)[0]

    blocks = {}
    for row in part('tab:blocks', 'table').splitlines():
        if '&' not in row or r'\bits' not in row:
            continue
        letter, = re.findall(r'\\slot\s+(\w)', row)
        digits = re.findall(r'\\bits\{(\d+)\}', row)
        width = int(row.split('&')[1])
        h, v = ('' if width == 1 else digits[0]), digits[-1]
        assert len(h) + 1 == len(v) == width
        blocks[letter] = h, v
    assert set(blocks) == set('GgXYZAa')
    guard = numbers(part('guard', 'equation'))
    joint = numbers(part('joint', 'equation'))
    assert sorted(guard) == list(range(21)) and sorted(joint) == list(range(84))
    rows = [numbers(row) for row in part('tab:gates', 'table').splitlines()
            if re.match(r'\s*[23]\s*&', row)]
    assert sorted((k, i) for k, i, *_ in rows) == [(2, 1), (2, 5), (3, 1), (3, 5), (3, 9)]
    return blocks, guard, joint, rows, numbers(part('onehinge', 'equation'))


def masks(blocks, word):
    return '7'.join(blocks[b][0] for b in word), ''.join(blocks[b][1] for b in word)


class Window:
    def __init__(self, blocks, guard, passes):
        self.words = passes
        self.blocks = blocks
        self.guard = guard
        self.size = 0
        self.pages = [[], [], [], []]
        self.required = []
        self.excluded = []
        self.ids = {}
        for i, word in enumerate(passes):
            h, v = masks(blocks, word)
            width = len(v)
            for r, c in product(range(3), range(width)):
                self.ids[i, r, c] = a = self.size
                self.size += 1
                if c:
                    self.edge(a - 1, a, (c - 1) % 2, int(h[c-1]) >> r & 1)
                if r:
                    self.edge(a - width, a, r + 1, int(v[c]) >> (r - 1) & 1)
            if len(passes) == 2:
                for j, b in enumerate(word):
                    if b in 'Gg':
                        self.required.append([self.ids[i, r, c] for r, c in self.cells(i, j)])

    def edge(self, a, b, p, forward):
        self.pages[p].append((a, b) if forward else (b, a))

    def cells(self, i, j):
        word = self.words[i]
        offset = len(masks(self.blocks, word[:j])[1])
        b = word[j]
        if b in 'Gg':
            return [(x//7 if b == 'G' else 2 - x//7, x % 7 + offset) for x in self.guard]
        assert b in 'Aa'
        return [(r, offset) for r in ([0, 1, 2] if b == 'A' else [2, 1, 0])]

    def registration(self, i, j, slot, shift):
        out = []
        for (r, c), (s, d) in zip(self.cells(i, slot), self.cells(j, slot), strict=True):
            assert r == s and (c-d) % 2 == 0
            pair = [self.ids[i, r, c], self.ids[j, s, d]]
            out.extend(pair[::-1] if (r + c + shift) % 2 else pair)
        return out

    def valid(self, word, ports):
        assert sorted(word) == list(range(self.size))
        pos = {x: i for i, x in enumerate(word)}
        for p, page in enumerate(self.pages):
            for a, b in page:
                assert pos[a] < pos[b]
                assert not any(pos[a] < pos[u] < pos[b] for u in ports.get(p, ()))
                assert not any(pos[a] < pos[c] < pos[b] < pos[d] for c, d in page)

    def rules(self):
        legal = set()
        for page in self.pages:
            assert len({x for edge in page for x in edge}) == 2 * len(page)
            for x, y in page:
                legal.add(frozenset([(x, y)]))
                for u, v in page:
                    if x != u:
                        legal.add(frozenset([(u, x), (y, u), (v, y)]))
        for word in self.required:
            for edge in pairwise(word):
                legal.add(frozenset([edge]))
        for word in self.excluded:
            legal.add(frozenset(pairwise(word[::-1])))
        return legal


def windows(blocks, guard):
    def make(*words):
        return Window(blocks, guard, words)

    for k in (2, 3):
        h = 4*k - 1
        g = make()
        g.size = h + 1
        for j, s in enumerate('+--+'*(k-1) + '+-+'):
            g.edge(j, j + 1, j % 2, s == '+')
        g.required.extend((0, i) for i in range(1, h+1)
                          if not any(y == i for page in g.pages for _, y in page))
        g.required.extend((i, h) for i in range(1, h, 4))
        yield 'gate' + str(k), g
    g = make('G')
    g.excluded.append(guard)
    yield 'unique', g
    for i, j in [(0, 0), (0, 1), (1, 1)]:
        g = make('G', 'G', 'G')
        g.required = [g.registration(0, 1, 0, i), g.registration(2, 1, 0, j)]
        g.excluded = [g.registration(0, 2, 0, z) for z in (0, 1)]
        yield f'joint{i}{j}', g
    for name, c in (('left', 0), ('right', 13)):
        g = make('Gg', 'Gg')
        for r in range(3):
            g.edge(g.ids[0, r, c], g.ids[1, r, c], 1, (r + c) % 2 == 0)
        g.excluded.append(g.registration(0, 1, c//7, 0))
        yield name, g
    for name, word, start, bit in [('next', 'GgA', 0, 0), ('prev', 'aGg', 2, 1)]:
        g = make(word, word)
        g.required.append(g.registration(0, 1, start, bit))
        g.excluded.append(g.registration(0, 1, 1, bit))
        yield name, g
    for a, b in product('XYZ', repeat=2):
        for d, pre, post, s, t, bit in [('east', 'G', 'gA', 0, 2, 0),
                                       ('west', 'aG', 'g', 3, 1, 1)]:
            g = make(pre + a + post, pre + b + post)
            g.required.append(g.registration(0, 1, s, bit))
            g.excluded.append(g.registration(0, 1, t, bit))
            yield d + a + b, g
    g = make('AXa', 'AYa')
    g.required.extend(g.registration(1, 0, z, 0) for z in (0, 2))
    yield 'comparison', g


def refutation(name, window, record):
    label, header, *lines = record.splitlines()
    assert label == name
    literals = {}
    for i in range(window.size):
        for j in range(i):
            ix = len(literals)//2 + 1
            literals[ix] = (j, i)
            literals[-ix] = (i, j)
    p, kind, count, m = header.split()
    assert (p, kind) == ('p', 'cnf') and int(count)*2 == len(literals)
    m = int(m)
    db = {}
    hints = 0
    rules = window.rules()
    for j, line in enumerate(lines, 1):
        row = list(map(int, line.split()))
        assert row[-1] == 0
        if j <= m:
            clause = frozenset(row[:-1])
            pairs = frozenset(literals[value] for value in clause)
            if pairs not in rules:
                assert len(pairs) == 3
                a, b = zip(*pairs)
                assert set(a) == set(b) and len(set(a)) == 3
        else:
            assert row[0] == j
            split = row.index(0)
            clause = frozenset(row[1:split])
            trace = row[split+1:-1]
            assert trace and all(v in literals for v in clause)
            truth = {-x for x in clause}
            assert not truth.intersection(clause)
            for i, ref in enumerate(trace):
                hints += 1
                earlier = db[ref]
                assert ref < j and not truth.intersection(earlier)
                uncertain = {v for v in earlier if -v not in truth}
                if i + 1 == len(trace):
                    assert not uncertain
                else:
                    assert len(uncertain) == 1
                    truth.update(uncertain)
        db[j] = clause
    assert not db[len(db)] and len(db) > m
    return m, len(db)-m, hints


def positive(blocks, guard, joint, rows, other):
    g = Window(blocks, guard, ('AXa', 'AYa'))
    assert sorted(other) == list(range(g.size))
    assert list(other[:6]) == g.registration(0, 1, 0, 1)
    assert list(other[72:78]) == g.registration(0, 1, 2, 1)
    pos = {a: i for i, a in enumerate(other)}
    crossings = []
    for p, edges in enumerate(g.pages):
        for a, b in edges:
            assert pos[a] < pos[b]
            for u, v in edges:
                if pos[a] < pos[u] < pos[b] < pos[v]:
                    crossings.append((p, tuple(sorted((min(a, b), min(u, v))))))
    assert sorted(crossings) == [(1, (1, 39)), (1, (9, 39)), (1, (39, 49)), (1, (39, 57))]
    Window(blocks, guard, ['G']).valid(guard, {1: guard[:3], 0: guard[-3:]})
    Window(blocks, guard, ['g']).valid([(2-x//7)*7+x%7 for x in guard], {})
    assert guard[:3] == (0, 7, 14) and guard[-3:] == (6, 13, 20)
    assert blocks['g'] == (
        ''.join(str((int(d)%2)*4 + (int(d)&2) + int(d)//4) for d in blocks['G'][0]),
        ''.join(str(3 - (int(d)%2)*2 - int(d)//2) for d in blocks['G'][1]))
    term = [x for x in joint if x % 14 in (0, 13)]
    assert term == [70, 28, 14, 56, 42, 0, 13, 55, 69, 27, 41, 83]
    Window(blocks, guard, ['X', 'Y']).valid(joint, {1: term})
    for b, c in (('X', 7), ('Y', 1)):
        h, v = blocks[b]
        assert (h[:c]+'55'+h[c:], v[:c]+2*v[c]+v[c:]) == blocks['Z']
    for k, signal, *word in rows:
        n, h = 4*k + 2, 4*k - 1
        g = Window(blocks, guard, ())
        g.size = n
        for j, sign in enumerate('+--+'*(k-1) + '+-++-'):
            g.edge(j, j + 1, j % 2, sign == '+')
        g.valid(word, {1: [0, n-1]})
        assert word[0] == 0 and n-1 in word[:-4] and h in word[-4:] and word.index(h) < word.index(signal)
        assert [a for a in word[-4:] if a in range(1, h, 4)] == [signal]
        assert all((a in word[-4:]) == (b in word[-4:]) for a, b in g.pages[1])


def read_heads(path):
    src = path.read_text(encoding='utf-8')
    head = src.split(r'\label{tab:heads}')[1].split(r'\end{table}')[0]
    digits = {}
    for line in head.splitlines():
        if r'\bits' not in line:
            continue
        k, = re.findall(r'\\slot\s+(\w)', line)
        a, b = re.findall(r'\\bits\{(\d+)\}', line)
        assert len(a)+1 == len(b) == int(line.split('&')[1])
        digits[k] = a, b
    assert set(digits) == set('DIJ')
    words = []
    for key in ('good', 'near', 'lower', 'flip'):
        part = src.split(r'\label{head'+key+'}')[1].split(r'\end{equation}')[0]
        words.append(numbers(part))
    return digits, tuple(words)


def check_heads(path, blocks, guard):
    digits, words = read_heads(path)
    masks_all = {**blocks, **digits}

    def joins(g, i, j):
        for r in range(3):
            g.edge(g.ids[i, r, 0], g.ids[j, r, 0], 1, r != 1)

    # The head orders are independent finite permutations. Each of
    # the three repaired orders is derived directly from the near list.
    for kind, (names, word) in enumerate(zip(('DIDJD', 'DJI', 'DJI', 'DIJ'), words, strict=True)):
        g = Window(masks_all, guard, names)
        if kind == 0:
            joins(g, 2, 4)
        if kind == 2:
            top = {v for (i, r, c), v in g.ids.items() if r == 0}
            g.pages = [[(a, b) for a, b in page if a not in top and b not in top]
                       for page in g.pages]
        ports = [g.ids[i, r, len(digits[names[i]][1])-1] for r in range(int(kind == 2), 3)
                 for i in list(range(len(names)))[::(-1)**r]]
        assert sorted(ports, key=word.index) == ports
        if kind != 1:
            g.valid(word, {0: ports})
            continue
        assert sorted(word) == list(range(g.size))
        left, right = g.ids[1, 2, 0], g.ids[2, 2, 0]
        assert (left, right) == (21, 30)
        pos = {a: i for i, a in enumerate(word)}
        crossings = []
        for p, page in enumerate(g.pages):
            for a, b in page:
                assert pos[a] < pos[b]
                assert p or not any(pos[a] < pos[k] < pos[b] for k in ports)
                crossings.extend((p,a,b,c,d) for c, d in page if pos[a] < pos[c] < pos[b] < pos[d])
        assert crossings == [(0,21,22,31,30), (3,21,18,27,30)]
        pages = g.pages
        for changed in ({left}, {right}, {left,right}):
            seq = list(word)
            if changed == {left}:
                seq.remove(left)
                seq.insert(seq.index(right), left)
            elif changed == {right}:
                seq.remove(right)
                seq.insert(seq.index(left)+1, right)
            else:
                i, j = seq.index(left), seq.index(right)
                seq[i], seq[j] = right, left
            g.pages = [[(b, a) if changed & {a, b} else (a, b) for a,b in page]
                       for page in pages]
            assert sorted(ports, key=seq.index) == ports
            g.valid(seq, {0: ports})

    pair = Window(masks_all, guard, ('DgA', 'DgA'))
    joins(pair, 0, 1)
    pair.excluded.append(pair.registration(0, 1, 1, 0))
    compare = Window(masks_all, guard, ('IgA', 'JgA'))
    compare.required.extend(compare.registration(1, 0, k, 0) for k in [1, 2])
    four = Window(masks_all, guard, ['DgA']*4)
    joins(four, 0, 2)
    joins(four, 1, 3)
    four.required.append([four.ids[i, r, c] for r, c in four.cells(0, 1)
                          for i in range(4)[::(-1)**(r+c)]])
    with gzip.open(HERE / 'corner-proofs.gz', 'rt', encoding='ascii') as fin:
        header, *records = fin.read().split('c proof ')
    assert not header
    cases = [('cornerJoin', pair), ('cornerTest', compare), ('cornerCross', four)]
    counts = [refutation(name, window, data)
              for (name, window), data in zip(cases, records, strict=True)]
    assert counts == [(622,428,1676), (291,239,699), (383,307,895)]
    print('Verified all four head orders, three repairs and three extra proofs from LaTeX.')


def main():
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tex', type=Path, default=HERE.parent / 'grid-hardness.tex')
    path = parser.parse_args().tex
    data = read_paper(path)
    positive(*data)
    with gzip.open(HERE / 'proofs.gz', 'rt', encoding='ascii') as fin:
        prefix, *records = fin.read().split('c proof ')
    assert not prefix
    totals = [refutation(name, g, record) for (name, g), record in
              zip(windows(*data[:2]), records, strict=True)]
    assert len(totals) == 29 and tuple(map(sum, zip(*totals))) == (35573, 25683, 194038)
    print('Verified the printed tables, the one-hinge order, both positive words and 29 refutations directly from LaTeX.')
    check_heads(path, *data[:2])


if __name__ == '__main__':
    main()
