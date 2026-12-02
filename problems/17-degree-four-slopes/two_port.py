#!/usr/bin/env python3
"""Exact straight-line substitution into a degree-two socket."""
from fractions import Fraction
from itertools import combinations


def edge(u, v):
    if u == v:
        raise ValueError("A drawn edge must have distinct endpoints")
    return frozenset((u, v))


def difference(a, b):
    return tuple(x - y for x, y in zip(a, b))


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def proper(points, edges):
    if len(set(points.values())) != len(points):
        return False
    for u, v in edges:
        p, q = points[u], points[v]
        delta = difference(q, p)
        axis = 0 if delta[0] else 1
        low, high = sorted((p[axis], q[axis]))
        for w, r in points.items():
            if w not in (u, v) and low < r[axis] < high and det(delta, difference(r, p)) == 0:
                return False
    return True


def near_zero_bound(terms):
    """Return a positive bound below which this polynomial has constant sign."""
    constant = next((i for i, term in enumerate(terms) if term), len(terms))
    tail = sum(map(abs, terms[constant + 1:]))
    if not tail:
        return Fraction(1, 2)
    return min(Fraction(1, 2), Fraction(abs(terms[constant])) / (2 * tail))


def small_scale(motions, edges):
    """Choose a positive scale before any coordinate or collinearity event."""
    bound = Fraction(1, 2)
    for u, v in combinations(motions, 2):
        p, a = motions[u]
        q, b = motions[v]
        for constant, linear in zip(difference(q, p), difference(b, a)):
            bound = min(bound, near_zero_bound((constant, linear)))
    for u, v in edges:
        p, a = motions[u]
        q, b = motions[v]
        ac, al = difference(q, p), difference(b, a)
        for w, (r, c) in motions.items():
            if w == u or w == v:
                continue
            bc, bl = difference(r, p), difference(c, a)
            bound = min(bound, near_zero_bound((det(ac, bc),
                                               det(ac, bl) + det(al, bc),
                                               det(al, bl))))
    return bound / 2


def substitute(points, edges, socket, terminals, template, template_edges, ports):
    """Replace socket by a scaled translate of template; return points, edges, scale."""
    points = {v: tuple(map(Fraction, p)) for v, p in points.items()}
    template = {v: tuple(map(Fraction, p)) for v, p in template.items()}
    if not proper(points, edges) or not proper(template, template_edges):
        raise ValueError("Parent and template must be proper drawings")
    u, v = terminals
    p, q = ports
    old_edges = {edge(u, socket), edge(v, socket)}
    if {e for e in edges if socket in e} != old_edges:
        raise ValueError("The socket must have precisely the two stated neighbors")
    if set(template) & (set(points) - {socket}):
        raise ValueError("Template labels must be fresh outside the deleted socket")
    at = points[socket]
    first, second = difference(at, points[u]), difference(at, points[v])
    cross = det(first, second)
    if not cross:
        raise ValueError("The two socket lines must be distinct")
    shift = det(difference(template[q], template[p]), second) / cross
    center = tuple(x + shift * d for x, d in zip(template[p], first))
    motions = {w: (r, (Fraction(0), Fraction(0))) for w, r in points.items() if w != socket}
    motions.update({w: (at, difference(r, center)) for w, r in template.items()})
    new_edges = (edges - old_edges) | template_edges | {edge(u, p), edge(v, q)}
    scale = small_scale(motions, new_edges)
    placed = {w: tuple(x + scale * a for x, a in zip(origin, motion))
              for w, (origin, motion) in motions.items()}
    if not proper(placed, new_edges):
        raise ValueError("No sufficiently small positive scale gives a proper substitution")
    assert det(difference(placed[p], points[u]), first) == 0
    assert det(difference(placed[q], points[v]), second) == 0
    return placed, new_edges, scale


def make_edges(*pairs):
    return {edge(u, v) for u, v in pairs}


def triangle(prefix):
    a, b, c = (prefix + suffix for suffix in ("a", "b", "c"))
    return {a: (0, 0), b: (3, 1), c: (1, 3)}, make_edges((a, b), (a, c), (b, c)), (a, b)


def verify_cycle():
    points = {"u": (0, 0), "v": (8, 0), "s": (3, 4)}
    edges = make_edges(("u", "v"), ("u", "s"), ("s", "v"))
    points, edges, _ = substitute(points, edges, "s", ("u", "v"),
                                  {"x": (0, 0), "y": (2, 1)}, make_edges(("x", "y")), ("x", "y"))
    assert edges == make_edges(("u", "v"), ("u", "x"), ("x", "y"), ("y", "v"))
    points, edges, _ = substitute(points, edges, "x", ("u", "y"), *triangle("x"))
    points, edges, _ = substitute(points, edges, "y", ("xb", "v"), *triangle("y"))
    assert edges == (triangle("x")[1] | triangle("y")[1]
                     | make_edges(("u", "v"), ("u", "xa"), ("xb", "ya"), ("yb", "v")))
    assert len(points) == 8 and len(edges) == 10
    return points, edges


def verify_shared_ports():
    points = {"u": (0, 0), "v": (8, 0), "s": (3, 4), "t": (4, -3)}
    edges = make_edges(("u", "v"), ("u", "s"), ("s", "v"), ("u", "t"), ("t", "v"))
    points, edges, _ = substitute(points, edges, "s", ("u", "v"), *triangle("s"))
    points, edges, _ = substitute(points, edges, "t", ("u", "v"), *triangle("t"))
    assert edges == (triangle("s")[1] | triangle("t")[1]
                     | make_edges(("u", "v"), ("u", "sa"), ("sb", "v"), ("u", "ta"), ("tb", "v")))
    assert len(points) == 8 and len(edges) == 11
    return points, edges


def verify_quartic_barrier():
    points = {"u": (0, 0), "v": (100, 0)}
    sockets = tuple(f"s{i}" for i in range(4))
    points.update({s: (10 * (i + 1), 2 * i + 1) for i, s in enumerate(sockets)})
    parent_ports = ("u", "v")
    edges = {edge(u, s) for u in parent_ports for s in sockets}
    directions = {Fraction(points[s][1] - points[u][1], points[s][0] - points[u][0])
                  for u in parent_ports for s in sockets}
    assert len(directions) == 8
    expected = set()
    for s in sockets:
        names = tuple(f"{s}-{i}" for i in range(5))
        template = {name: (i, i * i) for i, name in enumerate(names)}
        ports = names[0], names[-1]
        template_edges = {edge(a, b) for a, b in combinations(names, 2)} - {edge(*ports)}
        points, edges, _ = substitute(points, edges, s, ("u", "v"), template, template_edges, ports)
        expected |= template_edges | {edge("u", ports[0]), edge("v", ports[1])}
    assert edges == expected
    assert len(points) == 22 and len(edges) == 44
    assert all(sum(v in e for e in edges) == 4 for v in points)
    return points, edges


def verify_coincident_ports():
    points = {"u": (0, 0), "v": (8, 0), "s": (3, 4)}
    edges = make_edges(("u", "s"), ("s", "v"))
    drawing, links, _ = triangle("c")
    points, edges, _ = substitute(points, edges, "s", ("u", "v"), drawing, links, ("ca", "ca"))
    assert points["ca"] == (3, 4)
    assert edges == links | make_edges(("u", "ca"), ("ca", "v"))
    assert len(points) == 5 and len(edges) == 5
    return points, edges


if __name__ == "__main__":
    for name, run in (("Three-atom cycle", verify_cycle),
                      ("Sibling digons sharing both ports", verify_shared_ports),
                      ("Quartic Tutte barrier with four shared-port digons", verify_quartic_barrier),
                      ("Coincident child ports", verify_coincident_ports)):
        points, edges = run()
        print(f"{name}: {len(points)} vertices, {len(edges)} edges, proper exact drawing")
