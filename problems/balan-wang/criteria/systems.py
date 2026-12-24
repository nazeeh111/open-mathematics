"""Sparse degree-at-most-three equations and integer root isolation.
Variable order is part of the proof format. No numerical dependencies.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "four"))
from equilibrium import inverse_guess
from exact import RADIUS, SCALE, Interval, need, transpose

FIELDS = ("ortho", "trace", "clipped")
UPPER = [(j, k) for j in range(4) for k in range(j, 4)]


def layout(kind, bases):
    need(kind in FIELDS, "unknown optimization problem")
    n = 23 + 8 * len(bases) + {"ortho": 10, "trace": 0, "clipped": 52}[kind]
    it = iter(range(n))

    def array(q):
        return [[next(it) for _ in range(4)] for _ in range(q)]

    x = [[next(it) if j <= i else None for j in range(4)] for i in range(7)]
    t = next(it)
    u = array(len(bases))
    v = array(len(bases))
    b, eta, y, w = [], None, [], []
    if kind == "ortho":
        b = [next(it) for _ in UPPER]
    if kind == "clipped":
        b = [next(it) for _ in range(7)]
        eta = next(it)
        y = array(7)
        w = array(4)
    need(next(it, None) is None, "unused variable")
    return x, t, u, v, b, eta, y, w


def unpack(kind, bases, z):
    def get(i):
        if i is None:
            return 0
        if isinstance(i, list):
            return [get(j) for j in i]
        return z[i]

    return tuple(get(a) for a in layout(kind, bases))


def equations(kind, bases):
    """Terms are (coefficient, zero to three indices). None is a gauge zero."""
    x, t, u, v, b, eta, y, w = layout(kind, bases)
    eq = []
    if kind == "ortho":
        for j, k in UPPER:
            eq.append([(1, row[j], row[k]) for row in x] + [(-int(k == j),)])
    # In trace mode the matrix equation and normalization already imply trace seven.
    if kind == "clipped":
        for row, other in zip(x, y, strict=True):
            eq.append(
                [(1, j, j) for j in row]
                + [(-1, eta, j, k) for j, k in zip(row, other, strict=True)]
                + [(-1,)]
            )
    eq.append([(1, j, j) for row in u for j in row] + [(-1,)])
    for r, block in enumerate(bases):
        for j, i in enumerate(block):
            eq.append([(1, x[i][l], u[r][l]) for l in range(4)] + [(-1, t, v[r][j])])
        for l in range(4):
            eq.append(
                [(1, x[i][l], v[r][j]) for j, i in enumerate(block)]
                + [(-1, t, u[r][l])]
            )
    for i in range(7):
        for j in range(min(i + 1, 4)):
            terms = [
                (7 if kind == "trace" else 1, v[r][block.index(i)], u[r][j])
                for r, block in enumerate(bases)
                if i in block
            ]
            if kind == "ortho":
                terms.extend(
                    (-1, x[i][l], b[UPPER.index((min(l, j), max(l, j)))])
                    for l in range(4)
                )
            elif kind == "trace":
                terms.append((-1, t, x[i][j]))
            else:
                terms.extend([(-1, b[i], x[i][j]), (1, eta, b[i], y[i][j])])
                terms.extend((-1, eta, y[i][l], w[l][j]) for l in range(4))
            eq.append(terms)
    if kind == "clipped":
        eq.append([(4, eta), (-3, t, t)])
        for i in range(7):
            for j in range(4):
                eq.append(
                    [(1, y[i][l], x[r][l], x[r][j]) for r in range(7) for l in range(4)]
                    + [(-1, x[i][j])]
                )
        for l in range(4):
            for j in range(4):
                eq.append(
                    [(1, x[i][l], b[i], y[i][j]) for i in range(7)] + [(-1, w[l][j])]
                )
    return [[p for p in row if p[0] and None not in p] for row in eq]


def evaluate(eq, z):
    """Exact function and Jacobian with respective scales SCALE^3 and SCALE^2."""
    n = len(eq)
    need(type(z) is list and len(z) == n and all(type(v) is int for v in z), "center")
    values, jac = [], []
    for row in eq:
        total, grad = 0, [0] * n
        for c, *indices in row:
            val = c * SCALE ** (3 - len(indices))
            for i in indices:
                val *= z[i]
            total += val
            for index, i in enumerate(indices):
                v = c * SCALE ** (3 - len(indices))
                for a, j in enumerate(indices):
                    if a != index:
                        v *= z[j]
                grad[i] += v
        values.append(total)
        jac.append(grad)
    return values, jac


def invert(jac):
    """Only propose an approximate inverse. The defect is tested on exact entries."""
    return inverse_guess([[v // SCALE for v in row] for row in jac])


def isolate(kind, bases, z):
    eq = equations(kind, bases)
    f, jac = evaluate(eq, z)
    need(max(map(abs, z)) + RADIUS <= 4 * SCALE, "outside derivative box")
    inv = invert(jac)
    cols = [[(k, a) for k, a in enumerate(col) if a] for col in transpose(jac)]
    # A term c times a monomial of degree p has Jacobian row variation
    # bounded by |c| p(p-1) 4^(p-2) r on [-4,4] in each coordinate.
    lipschitz = [sum(abs(p[0]) * (0, 0, 2, 24)[len(p) - 1] for p in row) for row in eq]
    for i, row in enumerate(inv):
        residual = abs(sum(a * b for a, b in zip(row, f, strict=True)))
        need(2 * residual < RADIUS * SCALE**3, "large residual")
        defect = sum(
            abs((SCALE**3 if i == j else 0) - sum(row[k] * a for k, a in col))
            for j, col in enumerate(cols)
        )
        change = (
            RADIUS
            * SCALE
            * sum(abs(a) * c for a, c in zip(row, lipschitz, strict=True))
        )
        need(2 * (defect + change) < SCALE**3, "not a contraction")
    return unpack(kind, bases, [Interval(v - RADIUS, v + RADIUS) for v in z])
