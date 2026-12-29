"""Check the individual displayed routes and the exact signs they require."""

from itertools import product
from cases import axial, side, moves, signs, determinant, components


def cell(text):
    return frozenset(text)


def check_run(m, requirements, operations, contacts, lines, remote, changed):
    """Verify every compatible consecutive sign word and every written visit."""
    count = 0
    for word in product((1,-1), repeat=m-2):
        if any(word[j] != val for j, val in requirements.items()):
            continue
        points = signs(m, word)
        assert all(determinant([points[str(w)] for w in range(i,i+4)])*s > 0
                   for i,s in enumerate(word))
        rules = dict(moves(points))
        old = frozenset(map(axial, range(m)))
        mesh = old
        for names in operations:
            remove = frozenset(map(cell, names.split()))
            insert = rules[remove]
            assert remove <= mesh and not mesh & insert
            mesh = mesh - remove | insert
        assert len(old - mesh) == changed
        for other in product(*contacts):
            units = []
            internal = []
            crossed = set()
            for row in lines:
                pair, *parts = row.split()
                i,j = map(int,pair)
                assert i != j and i not in crossed and j not in crossed
                crossed.update((i,j))
                internal.append((i,j))
                tets = list(map(cell,parts))
                units += tets
                assert other[i] <= tets[0] and other[j] <= tets[-1]
                assert all(len(a & b) == 3 for a,b in zip(tets,tets[1:]))
            assert len(units) == len(mesh) and set(units) == mesh
            assert len(crossed) == len(other)
            before = tuple((i,i+1) for i in range(0,len(other),2))
            for exterior in remote:
                outside = tuple(tuple(map(int,s)) for s in exterior.split())
                assert components(before, outside) == components(tuple(internal), outside)+1
            count += 1
    return count


def test_three():
    # Faces are indexed in the order U,A1,A2,H3.
    seq = ['ab01 ab12', 'ab02 ab23']
    def check(u,ops,requirements,rows):
        return check_run(3,requirements,ops,[(cell(f),) for f in [u,'a12','a23','ab3']],
                         rows,['01 23'],3)
    return (check('ab0',seq,{},['03 ab03','12 a012 b012 b023 a023']) +
            check('b01',seq,{},['03 b012 b023 ab03','12 a012 a023']) +
            check('a01',seq+['a012 a023'],{0:-1},
                  ['03 a013 0123 b012 b023 ab03','12 a123']))


def test_six():
    # Table (4). An outgoing H6 continues into an untouched sector.
    head = [(side('a',i),) for i in range(4)]
    end = (side('a',5),side('b',5),cell('ab6'))
    L = head + [(side('a',4),), end]
    R = head + [(side('b',4),), end]
    X = head + [(side('a',4),), (side('b',4),)]
    first = ['ab12 ab23','ab13 ab34','ab14 ab45','a123 a134']
    second = ['ab34 ab45','ab23 ab35','ab12 ab25']
    last = ['ab01 ab12','ab02 ab23','ab03 ab34','ab04 ab45','b012 b023']
    common = ['01 24 35','01 25 34']
    a = check_run(6,{1:-1},first,L,[
        '05 ab01 ab15 ab56',
        '14 a124 1234 b123 b134 b145 a145',
        '23 a234'],common,4)
    b = check_run(6,{},second,R,[
        '05 ab01 ab15 ab56',
        '14 a125 b125 b235 b345',
        '23 a235 a345'],common,4)
    c = check_run(5,{},second,X,[
        '05 ab01 ab15 b125 b235 b345',
        '12 a125 a235',
        '34 a345'],common[:1],4)
    d = check_run(5,{1:-1},first,X,[
        '04 ab01 ab15 a145',
        '15 a124 1234 b123 b134 b145',
        '23 a234'],common[1:],4)
    e = check_run(6,{0:1},last,L,[
        '01 a012',
        '25 a023 0123 b123 b013 b034 b045 ab05 ab56',
        '34 a034 a045'],['01 23 45','04 15 23','05 14 23'],5)
    return a,b,c,d,e


if __name__ == '__main__':
    print('Three sectors', test_three())
    print('Table rows I through V', test_six())
