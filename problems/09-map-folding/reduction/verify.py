"""Order verifiers and constructive tests. No SAT solver is needed."""

import argparse
from itertools import product
from pathlib import Path
from random import Random

from blocks import BLOCKS, GUARD, JOINT, TEMPLATES
from local import Case, directed
from reduce_map import Formula, Map, Strip


def check_order(n, order, edges):
    if len(order) != n or set(order) != set(range(n)):
        raise ValueError('not a permutation')
    moves = [[] for _ in range(n)]
    stacks = [[] for _ in range(4)]
    for a, b, p in edges:
        moves[a].append((p, b))
        moves[b].append((p, -1))
    for x in order:
        for p, y in moves[x]:
            if y >= 0:
                stacks[p].append(y)
            elif not stacks[p] or stacks[p].pop() != x:
                raise ValueError(f'arrow or nesting violation at {x} on page {p}')


def raw_edges(word):
    """Read only the physical MV bits. The checkerboard-even cell is
    the lower of the two for a mountain, the upper for a valley.
    """
    n, rem = divmod(len(word) + 3, 5)
    if rem or n < 1 or set(word) - set('01'):
        raise ValueError('malformed input')
    bits = iter(word)
    for a in range(3 * n):
        r, c = divmod(a, n)
        if c < n - 1:
            yield directed(a, a + 1, c % 2, int(next(bits)) == (r + c) % 2)
        if r < 2:
            yield directed(a, a + n, r + 2, int(next(bits)) == (r + c) % 2)


def check_map(word, stack):
    check_order(3 * ((len(word) + 3) // 5), stack, raw_edges(word))


def check_strip(strip, order):
    edges = (directed(i, i + 1, i % 2, s) for i, s in enumerate(strip.forward))
    check_order(strip.size, order, edges)
    pos = {x: i for i, x in enumerate(order)}
    if any(x and y and max(pos[i] for i in x) >= min(pos[i] for i in y)
           for x, y in strip.tests):
        raise ValueError('comparison failed')


def exposed(w, edges, vertices, page):
    pos = {x: i for i, x in enumerate(w)}
    assert all(not (pos[a] < pos[x] < pos[b])
               for a, b, p in edges if p == page for x in vertices)


def printed_tables(path):
    from audit_print import read_paper
    from promises import WINDOW
    digits, guard, joint, rows, special = read_paper(path)
    assert (digits, guard, joint, special) == (BLOCKS, GUARD, JOINT, WINDOW)
    assert {(k, i): tuple(order) for k, i, *order in rows} == {
        (k, i): seq for k in TEMPLATES for i, seq in TEMPLATES[k].items()}


def finite_words():
    for k, templates in TEMPLATES.items():
        n = 4 * k + 2
        signs = '+--+' * (k - 1) + '+-++-'
        edges = [directed(i, i + 1, i % 2, s == '+') for i, s in enumerate(signs)]
        for high, w in templates.items():
            check_order(n, w, edges)
            assert w[0] == 0 and w.index(n - 1) < n - 4
            assert w.index(n - 3) >= n - 4 and w.index(high) > w.index(n - 3)
            assert set(range(1, n - 3, 4)) & set(w[-4:]) == {high}
            exposed(w, edges, [0, n - 1], 1)
            assert all((w.index(a) < n - 4) == (w.index(b) < n - 4)
                       for a, b, p in edges if p == 1)
    f = Case('guard')
    g = f.copy('G')
    check_order(21, GUARD, f.edges)
    assert GUARD[:3] == (0, 7, 14) and GUARD[-3:] == (6, 13, 20)
    exposed(GUARD, f.edges, GUARD[:3], 1)
    exposed(GUARD, f.edges, GUARD[-3:], 0)
    h, v = BLOCKS['G']
    assert BLOCKS['g'] == (
        ''.join(str(int(f'{int(d):03b}'[::-1], 2)) for d in h),
        ''.join(str(3 - int(f'{int(d):02b}'[::-1], 2)) for d in v))
    f = Case('joint')
    x, y = f.copy('X'), f.copy('Y')
    check_order(84, JOINT, f.edges)
    for arm, j in ((x, 7), (y, 1)):
        assert (arm.h[:j] + '55' + arm.h[j:],
                arm.v[:j] + arm.v[j] * 2 + arm.v[j:]) == BLOCKS['Z']
    first = (70, 28, 14, 56, 42, 0)
    last = (13, 55, 69, 27, 41, 83)
    assert tuple(i for i in JOINT if i % 14 in (0, 13)) == first + last
    exposed(JOINT, f.edges, first + last, 1)


def round_trip(formula, true, reserve=False):
    strip = formula.reduce(reserve=reserve)
    if reserve:
        assert len(strip.tests) == 3 * len(formula.variables) + len(formula.clauses) + 1
    order = formula.witness(true)
    check_strip(strip, order)
    grid = Map(strip)
    word = grid.labels()
    p, t = strip.size, len(strip.tests)
    assert grid.n == p * (28 + 30 * t) - 2 * sum(len(x | y) for x, y in strip.tests)
    assert len(word) == 5 * grid.n - 3
    stack = grid.lift(order)
    check_map(word, stack)
    assert grid.read(stack) == order
    rank = {x: j for j, x in enumerate(stack)}
    assert sorted(range(p), key=lambda i: rank[grid.cell(i, 0, 14)]) == order
    assert formula.decode(order) == set(formula.variables) & true
    # Every interior guard has a copy of the same satisfying assignment.
    # Use actual physical ranks in each of the three rows.
    for slot, block in enumerate(grid.words[0]):
        if slot in (0, len(grid.words[0]) - 1) or block not in 'Gg':
            continue
        for row, column in product(range(3), range(7)):
            for name, base in formula.base.items():
                def at(pass_id):
                    aligned = grid.starts[pass_id][slot] + column
                    return rank[grid.cell(pass_id, row, aligned)]
                normal = (row + column + (block == 'g')) % 2 == 0
                bit = (at(base + 1) < at(base + 7)) == normal
                assert bit == (name in true)
    return grid.n


def random_strips():
    rng = Random(3)
    for size in range(1, 9):
        for _ in range(10):
            order = list(range(size))
            rng.shuffle(order)
            edges = tuple(order.index(i) < order.index(i + 1) for i in range(size - 1))
            try:
                check_strip(Strip(edges, ()), order)
            except ValueError:
                continue
            tests = []
            if size > 1:
                for _ in range(4):
                    j = rng.randrange(1, size)
                    left = rng.sample(order[:j], rng.randrange(1, j + 1))
                    right = rng.sample(order[j:], rng.randrange(1, size - j + 1))
                    tests.append((set(left), set(right)))
            strip = Strip(edges, tuple(tests))
            grid = Map(strip)
            stack = grid.lift(order)
            check_map(grid.labels(), stack)
            assert grid.read(stack) == order


def gates():
    # Exhaust truth assignments for all one-clause formulas on three
    # names, allowing repeated literals, and test many gates at once.
    passed = 0
    for clause in product((-3, -2, -1, 1, 2, 3), repeat=3):
        f = Formula([clause])
        strips = (f.reduce(), f.reduce(reserve=True))
        for values in product((0, 1), repeat=3):
            true = {j + 1 for j, bit in enumerate(values) if bit}
            if any((abs(x) in true) == (x > 0) for x in clause):
                order = f.witness(true)
                for strip in strips:
                    check_strip(strip, order)
                assert f.decode(order) == true & set(f.variables)
                passed += 1
    print('Checked', passed, 'satisfying clause/assignment pairs.')
    for clauses, true in [
        ([(1, 1, 1)], {1}),
        ([(-1, -1, -1)], set()),
        ([(-1, 2, 3), (1, 2, -3), (1, -2, -3)], {1, 3}),
        ([(1, 2, 3), (-1, 2, 3), (1, -2, -3), (1, 3, 2)], {1, 2}),
    ]:
        print('Checked full three-row folds, compact and reserved widths',
              *(round_trip(Formula(clauses), true, flag) for flag in (False, True)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tex', type=Path)
    manuscript = parser.parse_args().tex
    if manuscript:
        printed_tables(manuscript)
    finite_words()
    print('All positive templates and port checks passed.')
    random_strips()
    gates()
