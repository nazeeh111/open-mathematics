"""Two fixed punctures without a common direct flip apex. Exact integer checks."""
from itertools import combinations, pairwise

TOP = frozenset((0, 1, 2))
BOTTOM = frozenset((6, 7, 8))
BASE = [(0,0,101), (1,0,101), (0,1,101), (5,-3,100), (-1,5,100), (-3,-1,100)]
BASE += [tuple(-x for x in p) for p in BASE]


def determinant(points, a, b, c, d):
    x, y, z = [[q-p for p,q in zip(points[a],points[i])] for i in (b,c,d)]
    return sum(x[i]*(y[(i+1)%3]*z[(i+2)%3]-y[(i+2)%3]*z[(i+1)%3]) for i in range(3))


def hull(points):
    facets = set()
    for tri in combinations(range(len(points)), 3):
        signs = [determinant(points,*tri,i) for i in range(len(points)) if i not in tri]
        if max(signs) <= 0 or min(signs) >= 0:
            assert all(signs), 'support is not a strict triangle'
            facets.add(frozenset(tri))
    assert len(facets) == 2*len(points)-4
    assert set().union(*facets) == set(range(len(points)))
    return facets


def flip_table(points, faces, puncture):
    result = {}
    for q in range(len(points)):
        if q in puncture:
            continue
        options = []
        for corner in sorted(puncture):
            a,b = sorted(puncture-{corner})
            other, = [g for g in faces if {a,b} <= g and g != puncture]
            tip, = other - {a,b}
            if q == tip:
                continue
            signs = [determinant(points,corner,tip,i,j) for i,j in ((q,a),(a,b),(b,q))]
            if min(signs)>0 or max(signs)<0:
                options.append(corner)
            else:
                assert min(signs)<0<max(signs), 'obstruction uses a non-strict inequality'
        if options:
            result[q] = options
    return result


def path(faces):
    faces = sorted(faces,key=sorted)
    adjacency = [{j for j,g in enumerate(faces) if len(g & f) == 2} for f in faces]
    def extend(i, unused):
        if not unused:
            return [i]
        for j in sorted(unused & adjacency[i]):
            tail = extend(j, unused-{j})
            if tail:
                return [i, *tail]
        return []
    for i in range(len(faces)):
        answer = extend(i, set(range(len(faces)))-{i})
        if answer:
            order = [faces[j] for j in answer]
            assert set(order) == set(faces) and len(order) == len(faces)
            assert all(len(a&b)==2 for a,b in pairwise(order))
            return order
    return []


def perturbed(points):
    # The moment-curve offsets explicitly resolve the original affine dependencies.
    scale = 10**8
    result = [tuple(scale*x + (i+1)**(k+1) for k,x in enumerate(p))
              for i,p in enumerate(points)]
    assert all(determinant(result,*four) for four in combinations(range(len(points)),4))
    return result


def main():
    base_faces = hull(BASE)
    scaled = [tuple(900*c for c in p) for p in BASE]
    extended = [*scaled, (2101,901,30001), (1301,2101,10001)]
    expected = base_faces.copy()
    for face, new in ((frozenset((3,4,11)),12), (frozenset((4,11,12)),13)):
        expected.remove(face)
        expected.update(frozenset((*side,new)) for side in combinations(sorted(face),2))
    for name, pts, target in [('base',BASE,base_faces), ('stacked',extended,expected)]:
        for variant, points in [('given',pts), ('general position',perturbed(pts))]:
            faces = hull(points)
            assert faces == target
            assert flip_table(points,faces,TOP) == {3:[1], 4:[2], 5:[0]}
            assert flip_table(points,faces,BOTTOM) == {9:[7], 10:[8], 11:[6]}
            assert path(faces-{TOP,BOTTOM})
            if name == 'base':
                outside = [v for v in range(12) if v not in TOP|BOTTOM]
                assert not any(path({f for f in faces-{TOP,BOTTOM} if q not in f}) for q in outside)
            else:
                order = path({f for f in faces-{TOP,BOTTOM} if 13 not in f})
                assert len(order) == 19
            assert path({f for f in faces if 0 not in f})
            print(name, variant, len(faces), 'strict facets; eligible apex sets 3,4,5 and 9,10,11')


if __name__ == '__main__':
    main()
