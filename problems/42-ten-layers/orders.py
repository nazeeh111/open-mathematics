"""Tests on connected sets of order pairs before a single cross-row gate.

A cut line encodes a selection test r,i,j (zero based) followed by a
set of vertices. Vertices use one-based wire labels in rank order.
The proof checker reconstructs all edges leaving the supplied set.
"""
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from projections import require
from rows import exchanged, grid, identity, thresholds
from suffix import Formula, window

ROOT = Path(__file__).resolve().parent
# Width of a row, rank step, changing rows, identical orders, fixed endpoints.
CASES = {"Walk1": (9, 1, 3, True, False), "Walk2": (9, 2, 3, True, True)}


def moves(vertex, twin, fixed):
    a, b = vertex
    for k in range(1 + fixed, len(a) - fixed):
        x, y = exchanged(a, (k,)), exchanged(b, (k,))
        if not twin:
            yield x, b
            yield a, y
        yield x, y


def cut(line, m, twin, fixed):
    rule, *records = line.split()
    r, i, j = map(int, rule)
    require(r in (0, 1) and 1 <= i < m-1 and 0 <= j < m, "selection test")
    require(i == j or (m == 9 and 3 <= i <= 5), "two-position test")
    vertices = set()
    for w in records:
        require(len(w) == (m if twin else 2*m), "bad order length")
        p = tuple(int(c)-1 for c in w)
        v = p[:m], p[:m] if twin else p[m:]
        for a in v:
            require(sorted(a) == list(range(m)), "bad rank permutation")
            if fixed:
                require(a[0] == 0 and a[-1] == m-1, "moved endpoint")
        rank = (min if i <= j else max)(v[r].index(i), v[r].index(j))
        require(rank == i, "selection test fails on a vertex")
        vertices.add(v)
    require((identity(m), identity(m)) in vertices, "missing reference order")
    return {w for v in vertices for w in moves(v, twin, fixed) if w not in vertices}


@lru_cache(None)
def coordinates(order):
    return tuple(sum((x >> i & 1) << (2*i) for i in range(len(order)))
                 for x in thresholds(order))


def words(pair):
    left, right = map(coordinates, pair)
    return frozenset(x | (y << 1) for i, x in enumerate(left) for y in right[:i+1])


def minimal(options):
    # Each alternative requires every word on its list. Supersets of
    # other lists are immaterial in a disjunction of such alternatives.
    result = []
    for z in sorted(options, key=lambda s: (len(s), sorted(s))):
        if not any(q <= z for q in result):
            result.append(z)
    return result


def instance(name, path=None):
    m, k, mode, twin, fixed = CASES[name]
    a = identity(m)
    p = exchanged(a, (k,))
    alt = (p if mode & 1 else a, p if mode & 2 else a)
    compulsory = grid(a, a) | grid(*alt)
    require(words((a, a)) | words(alt) == compulsory, "incorrect anchor")
    formula = Formula(2*m, 5)
    cross = []
    for i, j in combinations(range(2*m), 2):
        lit = formula.edge(0, i, j)
        if i % 2 == j % 2:
            formula.add(-lit)
        else:
            cross.append(lit)
    for x, y in combinations(cross, 2):
        formula.add(-x, -y)

    flags = {}

    def test(word):
        if word not in flags:
            b = 1 if word in compulsory else formula.var()
            flags[word] = b
            start = len(formula.clauses)
            formula.add_word(word)
            if b != 1:
                for idx in range(start, len(formula.clauses)):
                    formula.clauses[idx] += (-b,)
        return flags[word]

    for x in sorted(compulsory):
        test(x)
    alternatives = {}
    if path is None:
        path = ROOT / f"proofs/{name}.txt"
    for line in path.read_text().splitlines():
        outside = cut(line, m, twin, fixed)
        choices = {frozenset(x for x in words(v)-compulsory if window(x, 2*m) != (0, 0))
                   for v in outside}
        if frozenset() in choices:
            continue
        guard = []
        for option in minimal(choices):
            if option not in alternatives:
                b = formula.var()
                alternatives[option] = b
                for x in sorted(option):
                    formula.add(-b, test(x))
            guard.append(alternatives[option])
        formula.add(*guard)
    coordinates.cache_clear()
    return formula, tuple(range(2*m)), len(flags)
