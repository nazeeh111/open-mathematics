"""Exact rational Tutte drawing and equilibrium lift, with an integer rescaling."""

from fractions import Fraction
from functools import reduce
from math import gcd, lcm

from family import edges, neighbors


def average(near, fixed):
    """Solve Dirichlet equations by sparse elimination and back substitution."""
    zero = Fraction(0)
    unknown = set(near) - set(fixed)
    weights = {i: {j: Fraction(1) for j in near[i]} for i in near}
    stack = []
    while unknown:
        u = min(unknown, key=lambda t: (len(weights[t]), t))
        unknown.remove(u)
        nn = sorted(weights[u])
        den = sum(weights[u].values())
        rho = {j: weights[u][j] / den for j in nn}
        stack.append((u, rho))
        for i in nn:
            f = weights[i].pop(u)
            for j in nn:
                if i != j:
                    weights[i][j] = weights[i].get(j, zero) + f * rho[j]
    q = dict(fixed)
    for u, rho in reversed(stack):
        q[u] = tuple(sum(q[i][d] * t for i, t in rho.items()) for d in (0, 1))
    for u in set(near) - set(fixed):
        assert all(
            q[u][d] * len(near[u]) == sum(q[j][d] for j in near[u]) for d in (0, 1)
        )
    return q


def det2(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def integral(points):
    d = lcm(*(x.denominator for p in points for x in p))
    return [tuple(int(x * d) for x in p) for p in points]


def evaluate(p, q):
    return p[0] * q[0] + p[1] * q[1] + p[2]


def lift(faces, q):
    """Upper cap using unit stresses. Boundary slopes are left free."""
    links = [[] for _ in faces]
    for (i, j), row in edges(faces).items():
        if len(row) == 1:
            continue
        a, b = row
        v = next(k for k in faces[a] if k not in (i, j))
        if det2(q[i], q[j], q[v]) < 0:
            a, b = b, a
        x, y = q[i]
        u, v = q[j]
        jump = (y - v, u - x, x * v - y * u)
        links[a].append((b, jump))
        links[b].append((a, tuple(-r for r in jump)))
    planes = {0: (0, 0, 0)}
    order = [0]
    for i in order:
        for j, change in links[i]:
            p = tuple(x + y for x, y in zip(planes[i], change))
            if j not in planes:
                planes[j] = p
                order.append(j)
            assert planes[j] == p
    assert len(order) == len(faces)
    height = [None] * len(q)
    for j, t in enumerate(faces):
        for i in t:
            z = evaluate(planes[j], q[i])
            if height[i] is None:
                height[i] = z
            assert height[i] == z
    return height


def outer_triangle(faces, rim):
    a, b, c = rim
    fixed = {a: (0, 0), b: (1, 0), c: (0, 1)}
    near = neighbors(faces)
    pos = average(near, fixed)
    q = integral([pos[j] for j in range(len(near))])
    h = lift(faces, q)
    d = q[b][0]
    z = [
        d * (h[i] - h[a]) - x * (h[b] - h[a]) - y * (h[c] - h[a])
        for i, (x, y) in enumerate(q)
    ]
    scale = reduce(gcd, z)
    return [(x, y, z[i] // scale) for i, (x, y) in enumerate(q)]
