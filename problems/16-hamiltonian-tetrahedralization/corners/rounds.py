"""Cycle count and explicit marked orders for strict simultaneous exchanges."""

import sys
from collections import Counter
from itertools import product
from pathlib import Path

from angular import pairs

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from attachments.check import Geometry


def exchange(g, a, b):
    """Check intersection of the new axis with the open old interface."""
    side = sorted(a & b)
    if len(side) != 3:
        return None
    (v,) = a - b
    (w,) = b - a
    if g.det(*side, v) * g.det(*side, w) >= 0:
        return None
    determinants = [g.det(v, w, r, s) for r, s in pairs(side)]
    if not (min(determinants) > 0 or max(determinants) < 0):
        return None
    return [frozenset((v, w, r, s)) for r, s in pairs(side)]


def initial(G):
    """A list indexed by all triangles. The marked face is a placeholder."""
    return [frozenset(t) | {len(G.V)} for t in G.T]


def legal(G, rows):
    L = {i: [] for i in G.A}
    base = initial(G)
    geo = Geometry(dict(enumerate(rows)))
    for i, j in G.side:
        if G.F not in (i, j) and exchange(geo, base[i], base[j]):
            L[i].append(j)
    return L


def count(G, L):
    """Coefficient at k counts pairs (set of k strict flips, marked order)."""
    out = Counter()
    for red in G.cuts():
        holes = sorted(G.omitted(red))
        visits = G.cycle(red)
        options = [[i for i in L[h] if i not in holes] for h in holes]
        for hosts in product(*options):
            assert len(set(hosts)) == len(hosts) and G.F not in hosts
            # A matching on a linear list of available consecutive links.
            previous = current = Counter({len(hosts): 1})
            seq = visits + visits[:1]
            for k in range(2, len(visits)):
                a, i, j, b = seq[k - 2 : k + 2]
                later = current.copy()
                if j in L[i] and i not in hosts and j not in hosts:
                    common = G.side[i, j]
                    if (G.side[a, i] & common) != (G.side[j, b] & common):
                        later.update({r + 1: f for r, f in previous.items()})
                previous, current = current, later
            out.update(current)
    return [out[i] for i in range(max(out, default=-1) + 1)]


def repair(g, order, moves):
    """Replace each host by a three-cell path, respecting both contacts.

    The order has a retained host tetrahedron at either end, outside the cone.
    A move is an ordered pair (visited cell, omitted cell). The replacement
    sequence can be used again in a later round.
    """
    edited = {}
    for a, b in moves:
        assert a in order[1:-1] and b not in order
        new = exchange(g, a, b)
        assert new
        i = order.index(a)
        (first,) = [c for c in new if c >= a & order[i - 1]]
        (last,) = [c for c in new if c >= a & order[i + 1]]
        (mid,) = set(new) - {first, last}
        edited[a] = [first, mid, last]
    assert len(set().union(*[set(pair) for pair in moves])) == 2 * len(moves)
    return [d for c in order for d in edited.get(c, [c])]


def old_path(G):
    p = len(G.V)
    x, y, z = G.rim
    return [frozenset(t) for t in ((p + 1, p, x, y), (p, x, y, z), (p + 2, p, y, z))]


def construct(G, rows, red):
    """Use one available neighbor at each hole."""
    L = legal(G, rows)
    cells = initial(G)
    visits = G.cycle(red)[1:]
    holes = sorted(set(G.A) - {G.F} - set(visits))
    moves = [(cells[next(i for i in L[t] if i in visits)], cells[t]) for t in holes]
    old = old_path(G)
    order = old[:1] + [cells[i] for i in visits] + old[2:]
    return [moves], repair(Geometry(dict(enumerate(rows))), order, moves)
