"""A one-coordinate comparison. No other data files are read."""
from itertools import permutations
from stacked import Q, arcs, det, hull, meshes, count_paths
from fractions import Fraction

def coordinates(t):
    return ((8,0,0), (0,8,0), (0,0,8), (0,0,0),
            (-1-t,5,2), (2,-1,5), (2,2,-1), (5,2,2))

def verify_order(cells, faces):
    # Two letters denote a node for a pair of boundary triangles.
    path = ('AC ACbd BCbd BC BCab Babd ABad AB ABac Aacd ADcd AD '
            'ADbd Dbcd abcd Cabc CDbc CD CDac BDac BD').split()
    labels = 'ABCDabcd'
    data = [frozenset(labels.index(x) for x in p) for p in path]
    assert set(data) == {frozenset(t) for t in cells} | {
        frozenset([v for v in f if v<4]) for f in faces}
    assert len(data) == len(set(data))
    for x, y in zip(data, data[1:]):
        if len(x) > len(y):
            x, y = y, x
        if len(x) == 2:
            assert len(y) == 4 and any(x <= set(f) <= y for f in faces)
        else:
            assert len(x & y) == 3
    print('one order', ' '.join(path))


def positive_labels(P, cells):
    # Simultaneously permute the central tetrahedron and the four tips.
    # A cell list determines the normalized determinant vector.
    relation = set()
    for order in permutations(range(4)):
        labels = order + tuple(i+4 for i in order)
        points = [P[i] for i in labels]
        normalize = det(points, (0,1,2,3))
        word = tuple(normalize*det(points,q)>0 for q in Q)
        inverse = {v:i for i,v in enumerate(labels)}
        mesh = frozenset(frozenset(inverse[i] for i in t) for t in cells)
        relation.add((word,mesh))
        assert frozenset(range(4,8)) in mesh
        for i,j in arcs(points):
            assert frozenset((set(range(4,8)) - {4+j}) | {i}) in mesh
    assert len(relation) == len({s for s,_ in relation}) == len({m for _,m in relation}) == 6
    print('positive relabelings: 6 normalized sign vectors, 6 distinct cell lists')


def check():
    H = hull(coordinates(0))
    assert H == hull(coordinates(1))
    assert all(len([v for v in f if v<4]) == 2 for f in H)
    records = []
    for t in (0, 1):
        P = coordinates(t)
        z = {q:det(P,q) for q in Q}
        assert all(z.values())
        records.append(z)
        M = list(meshes(P,H))
        good = []
        for cells in M:
            nr = count_paths(cells,H)
            if nr:
                good.append((len(cells), nr))
                assert len(cells) == 15
                verify_order(cells, H)
                positive_labels(P, cells)
                print('positive mesh', ' '.join(''.join('ABCDabcd'[i] for i in x) for x in cells))
        print(f't={t} arcs={sorted(arcs(P))} meshes={len(M)} successes={good}')
        assert good == ([(15,8)] if t == 0 else [])
    q, = [q for q in Q if records[0][q]*records[1][q] < 0]
    assert q == (2,4,5,6)
    x, y = (z[q] for z in records)
    assert (x,y)==(9,-6)
    root = Fraction(x, x-y)
    print(f'only crossing: Cabc, determinants {x} and {y}, t={root}')
    W = coordinates(root)
    assert {q for q in Q if not det(W,q)} == {(2,4,5,6)}
    assert hull(W) == H

if __name__ == '__main__':
    check()
