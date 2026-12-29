"""Independent projection replay of the three positions in Corner assignments.

The homogeneous triples are the first three entries of the 25 site rows
of the first serial position of corners/splices.json. The apex is zero.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from orders import Disk, accepts, sides
from optimal import optimize
from check_orders import connected, forest, hull, direct, mono, powerset

RIM = (0, 2, 3)
BASE = [tuple(map(int, w)) for w in
        "012 023 034 045 051 156 167 172 273 378 389 394 495 596 698 687".split()]
ROWS = [
    (-41, -30, 499992),
    (240003, -119990, 500031),
    (499993, 25, 500050),
    (2, -499988, 499959),
    (49962, -179968, 500040),
    (99973, -149980, 500040),
    (139994, -259993, 500008),
    (210049, -239967, 499992),
    (90021, -350043, 500038),
    (69961, -270012, 499976),
    (1479985, -240020, 26000023),
    (99965, -1360037, 3000040),
    (300044, -660047, 26000018),
    (5434447723480200, -4315732337977024, 49207334788126918),
    (7399954, -13019956, 26000042),
    (1179984, -1239955, 2999949),
    (11559996, -11760012, 26000050),
    (1420046, -1480044, 2999997),
    (10260049, -13219989, 25999972),
    (3539985, -14659996, 25999991),
    (240002, -1899997, 3000025),
    (3660004, -13620000, 26000011),
    (619960, -1359970, 2999959),
    (3820007, -14180019, 25999949),
    (10540038, -12739978, 26000018),
]


def instance(position):
    P = [(Q(a+(position if i == 13 else 0), z), Q(b, z))
         for i, (a, b, z) in enumerate(ROWS)]
    T = [RIM]
    center = {}
    for t in BASE:
        if t != RIM:
            v = len(center)+10
            center[v] = t
            T += [(a, b, v) for a, b in sides(t)]
    d = Disk(P, RIM, T)
    assert all(len(set(sides(t)) & d.free) <= 1 for t in T)
    assert hull(d, d.S)
    return d, center


def models(d, center):
    # In a connected coloring an old monochromatic triangle forces
    # its center. Each shared same-color edge then forbids the other
    # center of that color, by a cycle of four compulsory spokes.
    for old in powerset(set(range(10))-set(d.F)):
        R = old | {0, 3}
        old_edges = {e for t in BASE for e in sides(t)}
        if not all(reaches(R, old_edges, root) for root in (0, 2)):
            continue
        fixed = [v for v, t in center.items() if mono(t, R)]
        possible = True
        forced = {}
        for v in fixed:
            tri = center[v]
            if any(e in d.S for e in sides(tri)):
                possible = False
                break
            forced[v] = tri[0] in R
            for w, other in center.items():
                if v != w and len(set(tri) & set(other)) == 2:
                    if w in fixed:
                        possible = False
                    forced[w] = not forced[v]
        if not possible:
            continue
        R |= {v for v, red in forced.items() if red}
        for L in powerset(set(center) - set(forced)):
            A = R | L
            if forest(d.S, A, d.n) and connected(d, A, d.E):
                yield A


def reaches(red, E, root):
    reached = {root}
    while True:
        old = len(reached)
        for a, b in E:
            if (a in red) == (b in red) and (a in reached or b in reached):
                reached.update((a, b))
        if len(reached) == old:
            return reached == (red if root == 0 else set(range(10))-red)


def replay(position):
    d, center = instance(position)
    count, defects = Counter(), Counter()
    for red in models(d, center):
        assert direct(d, red)
        G = set(d.S)
        for e in sorted(d.free):
            if mono(e, red) and forest(G | {e}, red, d.n):
                G.add(e)
        assert connected(d, red, G)
        defects[len(G-d.S)] += 1
        count[sum(mono(t, red) for t in d.T)] += 1
        def bfs(root):
            seq = [root]
            for v in seq:
                for u in sorted(d.N[v], key=lambda u: (u != 3, u)):
                    if ((v in red) == (u in red) and u not in seq
                            and tuple(sorted((v, u))) in G):
                        seq.append(u)
            return seq
        sequence = bfs(0)+bfs(2)[::-1]
        rank = d.order(sequence, G)
        assert rank is not None and sequence[1] == 3
        C = d.core(rank, G)
        assert accepts(C, red)
        assert optimize(d, rank, G, [0]+[1]*(len(d.T)-1)) is not None
    expected = {} if position < 2 else {3: 2, 4: 12, 5: 28, 6: 32, 7: 16}
    assert dict(count) == expected
    print('position', position, 'free sides', len(d.free),
          'colorings by omissions', dict(sorted(count.items())), 'additional sides', dict(sorted(defects.items())), flush=True)


if __name__ == '__main__':
    for i in (0, 1, 2):
        replay(i)
