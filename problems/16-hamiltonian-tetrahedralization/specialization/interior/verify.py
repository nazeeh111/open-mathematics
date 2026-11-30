"""Check the one-flat-quartet family and enumerate its limiting triangulations."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "obstruction"))
from enumerate import complex_data, orient, path_in_dual, triangulations

labels = "abcduvhk"
at_zero = [(0,0,0), (40,0,0), (50,30,0), (0,40,0), (10,10,40),
           (20,20,-30), (16,2,12), (22,30,-11)]
at_one = at_zero.copy()
at_one[3] = (0,40,-1)


def det(points, quad):
    return orient(*(points[i] for i in quad))


def positive_triangulations(points):
    tets, compatible, interior, incidence = complex_data(points)
    for triangulation in triangulations(compatible, interior, incidence):
        yield frozenset(frozenset(labels[i] for i in tets[j]) for j in triangulation)


def check_path(triangulation, path):
    sets = list(map(frozenset,path.split()))
    assert len(sets) == len(triangulation) and set(sets) == triangulation
    assert all(len(a&b) == 3 for a,b in zip(sets,sets[1:]))


def declared_path(path):
    target = frozenset(map(frozenset, path.split()))
    check_path(target,path)
    return target


def strict_facets(points):
    faces = set()
    for face in combinations(range(len(points)), 3):
        signs = [det(points,(*face,i)) for i in range(len(points)) if i not in face]
        if min(signs)>0 or max(signs)<0:
            faces.add(''.join(labels[i] for i in face))
    return faces


def main():
    changed = []
    for quad in combinations(range(len(labels)),4):
        v, w = det(at_zero,quad), det(at_one,quad)
        if v*w <= 0:
            changed.append((quad,v,w))
    assert changed == [((0,1,2,3),0,-1200)]
    expected = 'abh abv adu adv auh bcu bcv buh cdk cdu cvk dvk'.split()
    assert strict_facets(at_zero) == strict_facets(at_one) == set(expected)
    strict = declared_path('abuh abcu acdu abcd abdv bcdv cdvk')
    assert strict in positive_triangulations(at_one)
    crossing = declared_path('abuh abcu abcv acuv aduv cduv cdvk')
    larger_repair = declared_path('abcv acvk advk acdk acdu abcu abuh')
    leaves = set(map(frozenset,('abuh','cdvk')))
    all_limit = set(positive_triangulations(at_zero))
    assert {crossing,larger_repair} <= all_limit
    counts = Counter()
    for cells in all_limit:
        fixed = leaves<=cells
        respects = all(not (cell&set('uh') and cell&set('vk')) for cell in cells)
        traceable = path_in_dual(list(cells)) is not None
        counts[fixed,respects,traceable] += 1
    assert counts == {(True,True,False):2, (True,False,True):2, (True,False,False):1,
                      (False,True,True):16, (False,False,True):95, (False,False,False):3}
    flat = frozenset('abcd')
    side_points = (at_one, at_zero[:3] + [(0,40,1)] + at_zero[4:])
    top = frozenset('uh')
    for t,points in zip((1,-1),side_points):
        for quad in combinations(range(len(labels)),4):
            old_volume,current_volume = det(at_zero,quad), det(points,quad)
            if quad==(0,1,2,3):
                assert current_volume == -1200*t
            else:
                assert old_volume*current_volume > 0
        assert strict_facets(points) == set(expected)
        chamber = set(positive_triangulations(points))
        assert {cells for cells in chamber if flat not in cells} == all_limit
        failures = [cells for cells in chamber if flat in cells]
        assert len(failures) == 9
        for cells in failures:
            exposed = {True:set(), False:set()}
            for face in combinations(flat,3):
                tri = frozenset(face)
                other, = (tet for tet in cells if tet!=flat and tri<=tet)
                tip, = other-tri
                assert tip in 'uvhk'
                exposed[tip in top].add(tri)
            diagonals = {side:set.intersection(*(set(f) for f in triangles))
                         for side,triangles in exposed.items()}
            upper,lower = ('ac','bd') if t==1 else ('bd','ac')
            assert diagonals == {True:set(upper), False:set(lower)}
            assert path_in_dual(list(cells)) is not None
        print(f't={t:+d}: {len(chamber)} triangulations; all 119 clean; 9 crossed-diagonal failures.')
    print('Only abcd degenerates: 69 other signs fixed, 12 strict hull facets.')
    print('Seven-cell Hamiltonian path verified on the strict side.')
    print('119 limiting triangulations; five preserve both exterior leaves.')
    print('With both leaves fixed: two aligned and nontraceable, three crossing with two traceable.')


if __name__=='__main__':
    main()
