"""Exact cells for tap spacings (r/d,t/d) with 0 < r/d < t/d < 1/2.

A Cell represents the *relative interior* of the convex hull of its vertices.
The closures of neighboring cells therefore share edges, while the represented
sets are disjoint. The initial triangle's outer edges are excluded. Starting
with a segment or a point gives the corresponding lower-dimensional refinement.

A form (i,j,k) represents i*r/d + j*t/d + k. To distinguish zero, positive
and negative values of the forms, use chambers(forms). To distinguish order
and coincidence of every pair of sites, use chambers(difference_forms(sites)).
A consumer can apply split(cell, form) one test at a time. Refinement cannot
recover lower-dimensional cells previously omitted by the caller.

At each proper cut, continuity and convexity give three relatively open
pieces: two of the old dimension and their common cross-section. At a
supporting or disjoint line every point of the relative interior has the
same sign. Induction therefore gives exactly one cell per realizable sign
vector: the sign constraints themselves define a convex set. The equal-weight
mean of the extreme vertices is in the relative interior in all dimensions.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cached_property, lru_cache
from itertools import combinations, product
from math import gcd, lcm


def _cross(p, q, s):
    return (q[0] - p[0]) * (s[1] - p[1]) - (q[1] - p[1]) * (s[0] - p[0])


def _hull(points):
    pts = sorted({(F(x), F(y)) for x, y in points})
    if not pts:
        raise ValueError("a cell needs at least one vertex")
    if len(pts) == 1:
        return tuple(pts)

    def chain(ordered):
        side = []
        for p in ordered:
            while len(side) > 1 and _cross(side[-2], side[-1], p) <= 0:
                side.pop()
            side.append(p)
        return side

    return tuple(chain(pts)[:-1] + chain(reversed(pts))[:-1])


@lru_cache(maxsize=65536)
def _homogeneous(p):
    x, y = p
    h = lcm(x.denominator, y.denominator)
    return (x.numerator * (h // x.denominator), y.numerator * (h // y.denominator), h)


@dataclass(frozen=True, init=False)
class Cell:
    vertices: tuple

    def __init__(self, vertices):
        object.__setattr__(self, "vertices", _hull(vertices))

    @classmethod
    def _from_ordered(cls, vertices):
        cell = object.__new__(cls)
        object.__setattr__(cell, "vertices", tuple(vertices))
        return cell

    @property
    def dimension(self):
        return min(2, len(self.vertices) - 1)

    @cached_property
    def point(self):
        n = len(self.vertices)
        return tuple(sum(axis, F(0)) / n for axis in zip(*self.vertices))

    @cached_property
    def _hom(self):
        return tuple(_homogeneous(p) for p in self.vertices)


TRIANGLE = Cell(((0, 0), (0, F(1, 2)), (F(1, 2), F(1, 2))))


def normal_form(form):
    """Unoriented primitive line key. Constant and zero forms give None."""
    a, b, c = form
    if not (a or b):
        return None
    divisor = gcd(gcd(a, b), c)
    if (a or b) < 0:
        divisor = -divisor
    return (a // divisor, b // divisor, c // divisor)


def difference_forms(sites):
    """Distinct nonconstant lines on which a pair of sites coincide."""
    forms = set()
    for left, right in combinations(sorted(set(map(tuple, sites))), 2):
        line = normal_form(tuple(a - b for a, b in zip(left, right)))
        if line is not None:
            forms.add(line)
    return sorted(forms)


def sign(form, point):
    a, b, c = form
    x, y = point
    value = a*x + b*y + c
    return (value > 0) - (value < 0)


def _intersection(p, q, vp, vq):
    # Homogeneous coordinates avoid rounded comparisons and repeated Fraction
    # arithmetic in the common test where a line misses an existing cell.
    h = vp*q[2] - vq*p[2]
    return (F(vp*q[0] - vq*p[0], h), F(vp*q[1] - vq*p[1], h))


def split(cell, form):
    """Split the relative interior by one affine form. Return every piece."""
    a, b, c = form
    vertices = cell.vertices
    hom = cell._hom
    values = tuple(a*x + b*y + c*h for x, y, h in hom)
    if min(values) >= 0 or max(values) <= 0:
        return (cell,)
    n = len(vertices)
    if n == 2:
        q = _intersection(hom[0], hom[1], *values)
        return (Cell._from_ordered((vertices[0], q)), Cell._from_ordered((q,)),
                Cell._from_ordered((q, vertices[1])))
    left, section, right = [], [], []
    for i, (v, val) in enumerate(zip(vertices, values)):
        if val <= 0:
            left.append(v)
        if val >= 0:
            right.append(v)
        if val == 0:
            section.append(v)
        j = (i + 1) % n
        if val * values[j] < 0:
            q = _intersection(hom[i], hom[j], val, values[j])
            left.append(q)
            right.append(q)
            section.append(q)
    assert len(section) == 2
    return tuple(Cell._from_ordered(vs) for vs in (left, section, right))


def chambers(forms, parent=TRIANGLE):
    """Yield exact relative-open cells of all dimensions in a convex parent."""
    if not isinstance(parent, Cell):
        parent = Cell(parent)
    lines = list(dict.fromkeys(line for f in forms if (line := normal_form(f)) is not None))

    def crosses(line, region):
        a, b, c = line
        positive = negative = False
        for x, y, h in region._hom:
            val = a*x + b*y + c*h
            positive |= val > 0
            negative |= val < 0
            if positive and negative:
                return True
        return False

    stack = [(parent, lines)]
    while stack:
        cell, candidates = stack.pop()
        if cell.dimension == 0:
            yield cell
            continue
        active = [line for line in candidates if crosses(line, cell)]
        if not active:
            yield cell
            continue
        if cell.dimension == 1:
            # All cuts along an open segment can be sorted in one pass.
            h0, h1 = cell._hom
            v0, v1 = cell.vertices
            knots = set()
            for a, b, c in active:
                p = a*h0[0] + b*h0[1] + c*h0[2]
                q = a*h1[0] + b*h1[1] + c*h1[2]
                knots.add(_intersection(h0, h1, p, q))
            for knot in sorted(knots, reverse=v0 > v1):
                yield Cell._from_ordered((v0, knot))
                yield Cell._from_ordered((knot,))
                v0 = knot
            yield Cell._from_ordered((v0, v1))
            continue
        parts = split(cell, active[0])
        remaining = active[1:]
        stack.extend((part, remaining) for part in reversed(parts))


def _sweep_samples(forms):
    # Independent vertical decomposition of the open triangle. Critical
    # abscissae include all line crossings and all vertical lines.
    sides = [(1, 0, 0), (1, -1, 0), (0, 2, -1)]
    lines = [line for form in [*forms, *sides] if (line := normal_form(form)) is not None]
    xs = {F(0), F(1, 2)}
    for a, b, c in lines:
        if b == 0:
            xs.add(F(-c, a))
    for (a,b,c), (u,v,w) in combinations(lines, 2):
        if (det := a*v - u*b):
            xs.add(F(b*w - v*c, det))

    def samples(cuts, low, high):
        ordered = sorted({q for q in cuts if low <= q <= high} | {low, high})
        return ordered[1:-1] + [(p+q)/2 for p, q in zip(ordered, ordered[1:])]

    for x in samples(xs, F(0), F(1, 2)):
        ys = {(-a*x-c)/b for a,b,c in lines if b}
        for y in samples(ys, x, F(1, 2)):
            yield x, y


def self_test():
    forms = [*product(range(-2, 3), repeat=3), (4, 0, -1), (0, 8, -3), (4, 4, -2)]
    forms = sorted({q for f in forms if (q := normal_form(f)) is not None
                    and any(sign(q, p) > 0 for p in TRIANGLE.vertices)
                    and any(sign(q, p) < 0 for p in TRIANGLE.vertices)})
    def sig(p):
        return tuple(sign(f, p) for f in forms)
    cells = list(chambers(forms))
    signatures = {sig(c.point) for c in cells}
    assert all(0 < c.point[0] < c.point[1] < F(1, 2) for c in cells)
    assert len(cells) == len(signatures)
    assert signatures == {sig(p) for p in _sweep_samples(forms)}
    nested = [k for part in chambers(forms[::2]) for k in chambers(forms[1::2], part)]
    assert len(nested) == len(cells) and signatures == {sig(c.point) for c in nested}
    assert {c.dimension for c in cells} == {0, 1, 2}
    assert difference_forms([(0,0,0),(0,0,1),(2,0,-2)]) == [(1,0,-1),(2,0,-3)]
    # Only the open diagonal lies in this restricted parent. Its endpoints
    # cannot appear as representative points, even when implied by a test.
    segment = Cell(((F(1,8), F(1,4)), (F(3,8), F(1,2))))
    seg_forms = [(1,-1,0),(8,0,-1),(4,0,-1),(8,0,-3),(0,8,-3)]
    parts = list(chambers(seg_forms, segment))
    assert [part.dimension for part in parts] == [1,0,1]
    assert parts[1].point == (F(1,4), F(3,8))
    assert list(chambers(seg_forms, parts[1])) == [parts[1]]
    # At radius three, intersecting lines include multiple concurrent cuts.
    r3 = {q for f in product(range(-3, 4), repeat=3)
          if (q := normal_form(f)) and min(sign(q,p) for p in TRIANGLE.vertices) < 0
          and max(sign(q,p) for p in TRIANGLE.vertices) > 0}
    r3 = sorted(r3)
    sweep_signs = {tuple(sign(f,p) for f in r3) for p in _sweep_samples(r3)}
    generated = [tuple(sign(f,c.point) for f in r3) for c in chambers(r3)]
    assert len(generated) == len(sweep_signs) == 191 and set(generated) == sweep_signs
    return len(forms), [sum(c.dimension == d for c in cells) for d in range(3)]


if __name__ == "__main__":
    lines, counts = self_test()
    print(f"Checked {lines} distinct cutting lines against the vertical sweep.")
    print(f"Interior vertices, edges, chambers: {counts}")
