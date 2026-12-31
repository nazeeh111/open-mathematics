"""Exact resistive and dynamic one-port experiments."""

from fractions import Fraction as F

from .core import Box, Experiment, Instrument, number


def solve(a, b):
    """Small dense linear systems with exact rational arithmetic."""
    n = len(b)
    if len(a) != n or any(len(r) != n for r in a):
        raise ValueError("square system required")
    m = [[number(x) for x in row] + [number(y)] for row, y in zip(a, b)]
    for k in range(n):
        p = next((i for i in range(k, n) if m[i][k]), None)
        if p is None:
            raise ValueError("singular system")
        m[k], m[p] = m[p], m[k]
        q = m[k][k]
        m[k] = [t / q for t in m[k]]
        for i in range(n):
            if i != k:
                scale = m[i][k]
                m[i] = [x - scale * y for x, y in zip(m[i], m[k])]
    return [row[-1] for row in m]


def dirichlet(edges, voltage):
    """Edges carry resistance, output includes internal voltage and terminal current."""
    nodes = sorted({x for i, j, r in edges for x in (i, j)})
    if set(voltage) - set(nodes):
        raise ValueError("unknown terminal")
    g = {i: dict.fromkeys(nodes, F(0)) for i in nodes}
    for i, j, r in edges:
        if number(r) <= 0 or i == j:
            raise ValueError("edge needs two distinct endpoints and positive resistance")
        w = 1 / number(r)
        g[i][i] += w
        g[j][j] += w
        g[i][j] -= w
        g[j][i] -= w
    v = {i: number(u) for i, u in voltage.items()}
    hidden = [i for i in nodes if i not in v]
    b = [-sum(g[i][j] * v[j] for j in v) for i in hidden]
    v.update(zip(hidden, solve([[g[i][j] for j in hidden] for i in hidden], b)))
    return v, {i: sum(g[i][j] * v[j] for j in nodes) for i in voltage}


def chain(n=8, weak=9, normal=1, error="1/10"):
    """One high resistance, grounded left end and one volt at right, passive voltage taps."""
    if type(n) is not int or n < 2 or not number(weak) > number(normal) > 0:
        raise ValueError("expected n>=2 and weak resistance > normal resistance > 0")
    voltages = {}
    for k in range(1, n + 1):
        edges = [(i - 1, i, weak if i == k else normal) for i in range(1, n + 1)]
        voltages[f"edge{k}"] = dirichlet(edges, {0: 0, n: 1})[0]
    return Instrument(
        {w: w for w in voltages},
        [
            Experiment.simulate(f"tap{i}", 1, voltages, lambda v, i=i: v[i], error)
            for i in range(1, n)
        ],
    )


def star_triangle():
    """Static Y-Δ equivalence; adding a thermal capacity discloses the internal node."""
    star = [("hub", j, 1) for j in "abc"]
    tri = [(i, j, 3) for i, j in ("ab", "bc", "ac")]
    reports = {"star": "node", "triangle": "no node"}
    menu = []
    for drive in "abc":
        v = {j: int(j == drive) for j in "abc"}
        box = {}
        for name, net in [("star", star), ("triangle", tri)]:
            _, current = dirichlet(net, v)
            box[name] = Box.around([current[j] for j in "abc"])
        menu.append(Experiment("DC-" + drive, 1, box))
    # Laplace frequency s>0. Unit heat capacity at the hub contributes s to conductance.
    for s, cost in [(F(1, 10), 2), (F(1), 3), (F(3), 5)]:
        _, flux = dirichlet(
            star + [("hub", "reference", 1 / s)], {"a": 1, "b": 0, "c": 0, "reference": 0}
        )
        menu.append(
            Experiment(
                "Laplace-" + str(s),
                cost,
                {"star": Box.around(flux["a"], "1/50"), "triangle": Box.around(F(2, 3), "1/50")},
            )
        )
    return Instrument(reports, menu)
