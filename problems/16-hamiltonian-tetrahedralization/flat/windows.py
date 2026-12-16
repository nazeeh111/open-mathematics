"""Check every finite rule used in the four-contact theorem, including zero signs.

A sign domain is a superset. Different cells in a negative test are even
allowed to use signs that no single point configuration could realize.
"""

from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, pairwise, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
SIGN = {"-": (-1,), "+": (1,), "g": (0, 1), "l": (-1, 0), "=": (0,)}
ALL = (-1, 0, 1)


def digits(text):
    v = tuple(map(int, text))
    assert tuple(sorted(set(v))) == v
    return v


def words(text):
    return tuple(digits(s) for s in text.split())


def conditions(text):
    return {} if text == "." else {digits(w[1:]): SIGN[w[0]] for w in text.split()}


def rows(file):
    for line in (HERE / file).read_text(encoding="ascii").splitlines():
        yield line.split(" | ")


def faces(t, s):
    return [(t[:j] + t[j + 1 :], s * (-1) ** j) for j in range(4)]


def boundary(cells):
    """cells is a sequence of (sorted tuple, sign) records."""
    result = {}
    seen = set()
    for c, s in cells:
        assert s in (-1, 1)
        for f, d in faces(c, s):
            assert (f, d) not in seen
            seen.add((f, d))
            if f in result:
                assert result.pop(f) == -d
            else:
                result[f] = d
    return result


def tree_signs(cells):
    todo = set(cells)
    signs = {(0, 1, 2, 3): 1}
    todo.remove((0, 1, 2, 3))
    while todo:
        wall = boundary(signs.items())
        new = {}
        for c in todo:
            for f, d in faces(c, 1):
                if f in wall:
                    new[c] = -d * wall[f]
        assert new
        signs.update(new)
        todo.difference_update(new)
    return signs


@dataclass
class Window:
    label: str
    cells: tuple
    flat: tuple
    marks: tuple
    exception: dict
    polygons: tuple = ()

    def __post_init__(self):
        self.n = len(self.cells) + 3
        self.ground = tuple(range(self.n))
        self.quads = tuple(combinations(self.ground, 4))
        self.tree = tree_signs(self.cells)
        self.wall = boundary(self.tree.items())
        assert len(self.wall) == 2 * self.n - 4
        assert set(self.marks) <= self.wall.keys() and len(set(self.marks)) == 4
        self.initial = {c: ALL for c in self.quads}
        for f, d in self.wall.items():
            # The supporting plane meets the vertex set exactly in the facet.
            for i in self.ground:
                if i not in f:
                    c = tuple(sorted(f + (i,)))
                    s = (
                        0
                        if any(set(c) <= set(g) for g in self.polygons)
                        else d * (-1) ** c.index(i)
                    )
                    assert s in self.initial[c]
                    self.initial[c] = (s,)
        for c, s in self.tree.items():
            assert s in self.initial[c]
            self.initial[c] = (s,)
        for c in self.flat:
            assert 0 in self.initial[c]
            self.initial[c] = (0,)

    def propagate(self, constraints, detect_empty=False):
        domain = self.initial.copy()
        for c, signs in constraints.items():
            domain[c] = tuple(x for x in domain[c] if x in signs)
            assert domain[c]
        log = []
        while True:
            changed = False
            for quad, orders, labels in equations(self.n):
                values = tuple(scale(domain[c], s) for c, s in zip(quad, orders))
                restricted = prune(values)
                for c, v, s in zip(quad, restricted, orders):
                    result = scale(v, s)
                    if result != domain[c]:
                        if not result and detect_empty:
                            return None, log + [(c, (), labels)]
                        assert result and set(result) < set(domain[c])
                        domain[c] = result
                        log.append((c, result, labels))
                        changed = True
            if not changed:
                return domain, log


def windows():
    return {
        k: Window(k, words(c), words(z), words(m), conditions(g))
        for k, c, z, m, g in rows("windows.txt")
    }


def switches():
    for k, g, p, q in rows("switches.txt"):
        yield k, conditions(g), words(p), words(q)


def sign_of_order(t):
    return (-1) ** sum(u > v for u, v in combinations(t, 2))


@lru_cache(None)
def equations(n):
    output = []
    for a in combinations(range(n), 6):
        for x, y in combinations(a, 2):
            i, j, k, l = [u for u in a if u not in (x, y)]
            seq = [
                (x, y, u, v)
                for u, v in [(i, j), (k, l), (i, k), (l, j), (i, l), (j, k)]
            ]
            output.append(
                (
                    tuple(tuple(sorted(c)) for c in seq),
                    tuple(map(sign_of_order, seq)),
                    (x, y, i, j, k, l),
                )
            )
    return output


@lru_cache(None)
def scale(values, s):
    return values if s == 1 else tuple(-x for x in reversed(values))


@lru_cache(None)
def prune(values):
    """Every product sum with a zero result either has both signs or only zeros."""
    allowed = [set() for _ in range(6)]
    for entry in product(*values):
        a, b, c, d, e, f = entry
        triple = a * b, c * d, e * f
        if min(triple) < 0 < max(triple) or not any(triple):
            for domain, w in zip(allowed, entry):
                domain.add(w)
    return tuple(tuple(sorted(s)) for s in allowed)


def check_route(w, d, p, q):
    cell_list = p + q
    assert len(set(cell_list)) == len(cell_list)
    assert all(len(d[c]) == 1 and d[c][0] != 0 for c in cell_list)
    assert boundary((c, d[c][0]) for c in cell_list) == w.wall
    for side, path in enumerate([p, q]):
        assert all(len(set(a) & set(b)) == 3 for a, b in pairwise(path))
        assert set(w.marks[side]).issubset(path[0])
    assert any(
        set(a).issubset(p[-1]) and set(b).issubset(q[-1])
        for a, b in (w.marks[2:], w.marks[3:1:-1])
    )


def positives(data):
    tests = defaultdict(list)
    for key, guards, p, q in switches():
        w = data[key]
        domain, _ = w.propagate(guards)
        check_route(w, domain, p, q)
        tests[key].append(guards)
    # For T, U, V, W a strict single-tip test also permits deleting the
    # other tip and then extending the passage by that one original cell.
    for key, w in data.items():
        if not w.exception:
            assert tests[key] == [{}]
            continue
        if key in "TUVW":
            # Check that each single-tip deletion really gives Q, R or S,
            # with correct marks, flat words, and normalized inequalities.
            for tip in (w.n - 2, w.n - 1):
                tests[key].extend(shorter(w, tip, data))
        critical = tuple(w.exception)
        assert all(set(t) <= set(critical) for t in tests[key])
        for assignment in product(ALL, repeat=len(critical)):
            val = dict(zip(critical, assignment))
            ok = any(all(val[c] in signs for c, signs in t.items()) for t in tests[key])
            exclude = all(val[c] in signs for c, signs in w.exception.items())
            assert ok != exclude
    print("Verified", len(list(switches())), "switches for", len(data), "windows")


def shorter(w, tip, data):
    (cell,) = [t for t in w.cells if tip in t]
    marks = [tuple(x for x in cell if x != tip) if tip in f else f for f in w.marks]
    cells = set(w.cells) - {cell}
    other = 2 * w.n - 3 - tip
    rim = list(range(2, w.n - 2))
    if w.label == "T" and tip == w.n - 2:
        rim.reverse()
    poles = [0, 1] if 0 in next(c for c in cells if other in c) else [1, 0]
    perm = poles + rim + [other]
    out = data[{"T": "R", "U": "Q", "V": "R", "W": "S"}[w.label]]

    def permute(x):
        return tuple(sorted(perm[i] for i in x))

    def group(x):
        return {frozenset(x[:2]), frozenset(x[2:])}

    assert {permute(t) for t in out.cells} == cells
    assert group(list(map(permute, out.marks))) == group(marks)
    assert {permute(t) for t in out.flat} == set(w.flat)
    # The local orientation is normalized by the first cell of the fan.
    root = (0, 1, 2, 3)
    norm = w.tree[permute(root)] * sign_of_order(tuple(perm[:4]))
    result = []
    for c in out.exception:
        s = norm * sign_of_order(tuple(perm[i] for i in c))
        assert scale(out.exception[c], s) == w.exception[permute(c)]
        result.append({permute(c): (-s,)})
    return result
