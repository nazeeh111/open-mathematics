"""Check the reverse SAT translation against the original layer orders.

Every DIMACS clause is checked, including order and repeated literals.
For the small physical fixtures solve the resulting clauses directly by
unit propagation and binary branching. Reconstruct every model as a stack.
"""

from itertools import permutations, product
from pathlib import Path
import sys

from fixtures import FIXTURES
from verify import check_map, raw_edges


def small_orders():
    """Enumerate stacks first. An order determines every label."""
    result = {}
    for n, total in [(1, 6), (2, 60)]:
        width = 5*n-3
        layer = {''.join(w): set() for w in product('01', repeat=width)}
        for order in permutations(range(3*n)):
            at = {v: j for j, v in enumerate(order)}
            intervals = [[] for _ in range(4)]
            digits = []
            for cell in range(3*n):
                r, c = divmod(cell, n)
                edges = []
                if c+1 < n:
                    edges.append((cell+1, c % 2))
                if r+1 < 3:
                    edges.append((cell+n, 2+r))
                for other, page in edges:
                    a, b = at[cell], at[other]
                    digits.append(str((r+c+(a>b)) % 2))
                    intervals[page].append((min(a, b), max(a, b)))
            if not any(a < c < b < d for side in intervals
                       for a, b in side for c, d in side):
                layer[''.join(digits)].add(order)
        assert sum(map(len, layer.values())) == total
        result.update(layer)
    return result


SMALL = small_orders()
CASES = [(w, len(v)) for w, v in SMALL.items()] + [('', 0), ('22', 0), ('000', 0)] + FIXTURES


def expected(word):
    n, rem = divmod(len(word)+3, 5)
    if rem or not n or set(word) - set('01'):
        yield (1, 1, 1)
        yield (-1, -1, -1)
        return
    cells = range(3*n)

    def var(i, j):
        return 1 + i*(3*n)+j

    for i, j in product(cells, repeat=2):
        if i == j:
            yield (-var(i, i),)*3
        else:
            yield var(i, j), var(j, i), var(j, i)
    for i, j, k in product(cells, repeat=3):
        yield -var(i, j), -var(j, k), var(i, k)
    # MapFolding.segments lists transverse hinges first.
    hinges = sorted(raw_edges(word), key=lambda e: (e[2] < 2, min(e[0], e[1])))
    for i, j, _ in hinges:
        yield (var(i, j),)*3
    for (i, j, p), (k, h, q) in product(hinges, repeat=2):
        if p == q:
            yield -var(i, k), -var(k, j), -var(j, h)
        else:
            yield var(i, j), -var(i, j), -var(i, j)


def models(rows, size):
    """Enumerate complete Boolean models of a small regression case."""
    variables = set(range(1, size+1))

    def search(formula, values):
        while formula:
            keep = []
            before = len(values)
            for row in formula:
                if any(a in values for a in row):
                    continue
                live = tuple(a for a in row if -a not in values)
                if not live:
                    return
                if len(live) == 1:
                    values.add(live[0])
                else:
                    keep.append(live)
            formula = keep
            if len(values) == before:
                break
        if len(values) == size:
            yield values
            return
        var = abs(min(formula, key=len)[0]) if formula else min(variables - {abs(a) for a in values})
        assert var not in values and -var not in values
        yield from search(formula, values | {var})
        yield from search(formula, values | {-var})

    clean = [tuple(dict.fromkeys(row)) for row in rows if not any(-a in row for a in row)]
    yield from search(clean, set())


def check(word, count, size, rows):
    n, rem = divmod(len(word)+3, 5)
    if n and not rem and not (set(word) - set('01')):
        assert size == (3*n)**2
        assert len(rows) == (3*n)**2 + (3*n)**3 + 5*n-3 + (5*n-3)**2
    else:
        assert size == 1
    assert rows == list(expected(word))
    assert all(1 <= abs(x) <= size for row in rows for x in row)
    solutions = set()
    for model in models(rows, size):
        assert all(any(a in model for a in row) for row in rows)
        v = range(3*n)
        rank = [sum(1+i*(3*n)+j in model for i in v) for j in v]
        assert sorted(rank) == list(v)
        order = tuple(sorted(v, key=rank.__getitem__))
        check_map(word, order)
        assert order not in solutions
        solutions.add(order)
    assert len(solutions) == count, (word, len(solutions), count)
    if word in SMALL:
        assert solutions == SMALL[word]
        return
    print(repr(word), size, 'variables,', len(rows), 'clauses,', count, 'models', flush=True)


def verify(stream):
    for word, count in CASES:
        header = next(stream).split()
        assert header[:2] == ['p', 'cnf']
        variables, length = map(int, header[2:])
        rows = []
        for _ in range(length):
            a, b, c, z = map(int, next(stream).split())
            assert z == 0
            rows.append((a, b, c))
        check(word, count, variables, rows)
    assert not stream.read().strip()
    print(len(CASES), 'exports checked, including all', len(SMALL),
          'label words of widths one and two and all their orders.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    if sys.argv[1:] == ['--words']:
        for word, _ in CASES:
            print(word)
    elif len(sys.argv) == 2:
        with Path(sys.argv[1]).open(encoding='ascii') as stream:
            verify(stream)
    else:
        raise SystemExit('expected --words or the file of concatenated DIMACS cases')
