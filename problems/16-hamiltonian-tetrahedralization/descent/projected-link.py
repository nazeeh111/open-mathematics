"""Verify frozen-cell deletion for a nonregular three-interior-site link."""
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
from runpy import run_path

oracle = run_path(str(Path(__file__).resolve().parents[1] / 'obstruction/enumerate.py'))
uv = [(40,0), (-20,20), (-20,-20), (8,-2), (-1,5), (-7,-3)]
heights = [100,100,100,85,89,78]
link = {'013','035','345','134','124','245','025'}
frozen = {'0134','1245'}
steps = [
    ('0235', {'035','025'}, {'023','235'}),
    ('2345', {'245','345','235'}, {'234'}),
    ('1234', {'234','124','134'}, {'123'}),
    ('0123', {'013','123','023'}, {'012'}),
]


def area(a,b):
    return a[0]*b[1]-a[1]*b[0]


def main():
    for i,left,right,first,last in [(3,5,4,0,1), (4,3,5,1,2), (5,4,3,2,0)]:
        directions = [tuple(a-b for a,b in zip(uv[k],uv[i])) for k in (left,right,first,last)]
        back, forward, u, v = directions
        coefs = [(Fraction(-area(g,v), area(u,v)), Fraction(-area(u,g), area(u,v)))
                 for g in (back, forward)]
        assert coefs == [(Fraction(179,380),Fraction(1,380)),
                         (Fraction(1,380),Fraction(-121,380))]

    scale = lcm(*heights)
    points = [(u*(scale//h),v*(scale//h),scale//h) for (u,v),h in zip(uv,heights)] + [(0,0,0)]
    assert all(oracle['orient'](*(points[i] for i in t)) for t in combinations(range(7),4))

    def all_meshes(pts):
        tets, compatible, interior, incidence = oracle['complex_data'](pts)
        return {frozenset(''.join(map(str,tets[i])) for i in ids)
                for ids in oracle['triangulations'](compatible,interior,incidence)}

    before, after = all_meshes(points), all_meshes(points[:6])
    assert (len(before),len(after)) == (26,6)
    current, retained = set(link), set(frozen)
    def check():
        mesh = frozenset({f+'6' for f in current} | retained)
        assert mesh in before
    check()
    for cell, remove, add in steps:
        assert remove <= current and not add & current
        current = (current - remove) | add
        retained.add(cell)
        check()
    assert current == {'012'} and frozenset(retained) in after
    initial = {f+'6' for f in link} | frozen
    for mesh in (initial,retained):
        assert oracle['path_in_dual']([tuple(map(int,t)) for t in sorted(mesh)])
    print('Nonregular link: all three cyclic ratios < 1/121.')
    print('Four strict exchanges, 2 frozen cells retained, both Hamiltonian meshes verified.')


if __name__ == '__main__':
    main()
