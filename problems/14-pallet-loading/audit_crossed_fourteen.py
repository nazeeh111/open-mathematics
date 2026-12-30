"""Recompute the fourteen-vacancy proof directly from the article's table.

This checks the whole open cone using pairs of coefficients. The ordering test
at the two extremal rays is exact for all positive scales. The sample integers
name the cuts and the illustration, without restricting any comparison to the
sample. The final tests exercise the grid reader and the project verifier.
"""

from collections import Counter
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from types import SimpleNamespace
import re

from crossed_slots import Slots, _fourteen
from cyclic import Grid, verify_grids


@dataclass(frozen=True)
class Pair:
    i: int
    j: int

    def at(self, scale, step):
        return self.i * scale + self.j * step

    def __add__(self, other):
        return Pair(self.i + other.i, self.j + other.j)

    def __sub__(self, other):
        return Pair(self.i - other.i, self.j - other.j)

    def __rmul__(self, k):
        return Pair(k * self.i, k * self.j)

    def __lt__(self, other):
        # Only used by the open-cone assertion inside _fourteen.
        return self.at(9, 2) < other.at(9, 2)


ZERO, UNIT, STEP = Pair(0, 0), Pair(1, 0), Pair(0, 1)
XRAY, YRAY = (13, 3), (9, 2)


def table(source):
    entries = [
        (Pair(int(i), int(j)), Pair(int(u), int(v)))
        for i, j, u, v in re.findall(
            r"\\slotpoint\{(-?\d+),(-?\d+)\}\{(-?\d+),(-?\d+)\}", source
        )
    ]
    assert len(entries) == 36
    left, p, q1, q2, r = [tuple(entries[i:35:5]) for i in range(5)]
    right = tuple(
        (12 * UNIT + STEP - x, 6 * UNIT - 7 * STEP - y) for x, y in left
    )
    return left + right, p, q1 + q2, r + (entries[-1],)


def ordered(points, maximum, ray):
    cuts = sorted(set(points), key=lambda point: point.at(*ray))
    assert (cuts[0], cuts[-1]) == (ZERO, maximum)
    for left, right in zip(cuts, cuts[1:]):
        d = right - left
        # A nonzero difference of the same sign at the two extremal
        # rays is strictly positive everywhere in the open interval.
        assert d != ZERO and d.at(4, 1) >= 0 and d.at(5, 1) >= 0
        assert d.at(*ray) > 0
    return {value: index for index, value in enumerate(cuts)}


def verify_formula(data):
    holes, p, q, r = data
    a, b = 3 * UNIT - STEP, 3 * UNIT - STEP
    D, E = b - UNIT, UNIT
    X, Y = 14 * UNIT, 7 * UNIT - 7 * STEP
    generic = SimpleNamespace(a=a, b=b, A=UNIT, E=E, v=Y-a, k=14)
    compiled = tuple(
        tuple((x if x else ZERO, y if y else ZERO) for x, y in group)
        for group in _fourteen(generic)
    )
    assert compiled == data

    xcuts, ycuts = {ZERO, X}, {ZERO, Y}
    for points, width, height in ((holes, D, E), (p, ZERO, a), (q, b, ZERO)):
        for x, y in points:
            xcuts.update((x, x + width))
            ycuts.update((y, y + height))
    sx = ordered(xcuts, X, XRAY)
    sy = ordered(ycuts, Y, YRAY)
    assert (len(sx), len(sy)) == (29, 22)
    xlist, ylist = list(sx), list(sy)
    entries = Counter()
    mixed = Counter()
    # Include the last column and row to test the two wall terms.
    for x, y in product(xlist, ylist):
        i, j = sx[x], sy[y]
        u = int(x != X and y != Y)
        f = sum(sx[w] <= i and sy[h] <= j < sy[h+a] for w, h in p)
        hflag = sum(sy[h] <= j and sx[w] <= i < sx[w+b] for w, h in q)
        for c, d in holes:
            hot_x = sx[c] <= i < sx[c+D]
            hot_y = sy[d] <= j < sy[d+E]
            u -= hot_x and hot_y
            f -= sx[c] <= i and hot_y
            hflag -= sy[d] <= j and hot_x
        f -= x == X and y != Y
        hflag -= y == Y and x != X
        assert 0 <= f <= u <= 1 and 0 <= hflag <= u
        if x != X and y != Y:
            entries[u, f, hflag] += 1
        if f and hflag:
            for dx, dy in product(range(2), repeat=2):
                mixed[xlist[i+dx], ylist[j+dy]] += (-1)**(dx+dy)
    assert entries == {
        (0, 0, 0): 212, (1, 0, 0): 90, (1, 1, 0): 90,
        (1, 0, 1): 87, (1, 1, 1): 109,
    }
    expected = Counter(p + q + ((X, Y),))
    expected.subtract(holes + r)
    assert mixed == expected
    print("coefficient check", len(sx), len(sy), dict(entries))
    return mixed


def verify_display(source, data, mixed):
    for tag, group in zip("HPQR", data):
        literal = re.search(r"\\def\\slots" + tag + r"\{([^}]+)\}", source)[1]
        display = sorted(tuple(map(int, item.split("/"))) for item in literal.split(","))
        actual = sorted((x.at(*XRAY), y.at(*YRAY)) for x, y in group)
        assert display == actual
    dx = {}
    for (x, y), value in mixed.items():
        if value:
            assert value == 1 or value == -1
            name = x.at(*XRAY), (1 if value > 0 else -1)
            assert name not in dx
            dx[name] = y.at(*YRAY)
    names = sorted({x for x, _ in dx})
    assert len(names) == 14
    for label, entries in (
        ("x", names),
        ("y_+", [dx[x, 1] for x in names]),
        ("y_-", [dx[x, -1] for x in names]),
    ):
        row = re.search(r"(?m)^ " + re.escape(label) + r"\s*((?:&\d+){14})", source)
        assert [int(t) for t in row[1][1:].split("&")] == entries
    print("displayed coordinates and", len(dx), "nonzero mixed corners checked")


def verify_reader():
    # EG-Ag=1. These two parametrizations approach opposite boundaries
    # of the cone as g grows.
    seen = 0
    for g in (2, 3, 17, 2**137):
        for E, residue, multiplier in ((4*g+1, 4, 1), (5*g-1, 5*g-6, g-1)):
            for k in (1, 2**71):
                A, G = k*E + residue, k*g + multiplier
                a, b = 3*E-g, 3*A-G
                assert E*G - A*g == 1
                for m in (5, 6, 2**51):
                    z = Slots(a, b, 14, m)
                    plan = z.construction()
                    grids = [
                        Grid(x, y, w, h, width // w, height // h)
                        for x, y, width, height, w, h in plan.grids
                    ]
                    assert verify_grids(z.W, z.H, z.a, z.b, z.n, grids)
                    seen += 1
    print("project verifier accepted", seen, "complete grid packings")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The symbolic audit requires Python assertions. Disable optimization.")
    tex = Path(__file__).with_name("crossed-slots.tex").read_text()
    groups = table(tex)
    verify_display(tex, groups, verify_formula(groups))
    verify_reader()
