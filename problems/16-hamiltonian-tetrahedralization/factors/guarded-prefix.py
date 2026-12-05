"""Replay all guarded insertion orders and parity demands for two exact fixtures."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

from collapsible import Geometry, construct, fill, verify


def rich_planes(points):
    geometry = Geometry(points)
    planes = set()
    for t in combinations(range(len(points)), 3):
        members = frozenset(i for i in range(len(points)) if geometry.side(t,i)==0)
        if len(members) >= 4:
            planes.add(members)
    return planes


def hull_triangles(geometry, subset):
    result = set()
    for f in combinations(sorted(subset), 3):
        signs = [geometry.side(f, i) for i in subset if i not in f]
        if min(signs)>=0 or max(signs)<=0:
            assert all(signs), 'nonsimplicial prefix'
            result.add(f)
    assert len(result) == 2*len(subset)-4
    return result


def main():
    points = [(3,0,0),(-3,0,0),(0,4,0),(0,-4,0),(1,0,5),(0,0,-5),(2,2,3)]
    guard = (2,3,4,5)
    planes = rich_planes(points)
    assert planes == {frozenset((0,1,2,3)),frozenset((0,1,4,5))}
    geometry = Geometry(points)
    for plane in planes:
        f = tuple(sorted(plane))[:3]
        signs = [geometry.side(f,i) for i in guard]
        assert min(signs)<0<max(signs)

    histogram = Counter()
    for tail in permutations((0,1,6)):
        order = guard + tail
        cells, steps = construct([points[i] for i in order])
        local = Geometry([points[i] for i in order])
        for i in range(4,len(order)+1):
            hull_triangles(local,range(i))
        sides = {}
        for t in cells:
            for i in t:
                f = tuple(j for j in t if j!=i)
                sides.setdefault(f,[]).append(local.side(f,i))
        assert all(n for values in sides.values() for n in values)
        assert {f for f, values in sides.items() if len(values)==1} == hull_triangles(local,range(7))
        assert all(len(values)==1 or (len(values)==2 and values[0]*values[1]<0)
                   for values in sides.values())
        for length in range(0,len(cells)+1,2):
            for odd in combinations(cells,length):
                verify(cells,fill(steps,odd),odd)
        histogram[len(cells)] += 1
    assert histogram == {7:3,8:3}
    print('Two rich planes; six orders; 576 parity demands verified.')

    alive = set(range(len(points)))
    removed = []
    while len(alive)>4:
        faces = hull_triangles(geometry,alive)
        degree = {v:sum(v in f for f in faces) for v in alive-set(guard)}
        i = min(degree,key=lambda v:(degree[v],v))
        assert degree[i] <= min(6,len(alive)-1)
        removed.append(i)
        alive.remove(i)
    cells,steps = construct([points[i] for i in guard+tuple(reversed(removed))])
    odd_free = fill(steps,())
    verify(cells,odd_free,())
    repeats = len(odd_free)-len(cells)
    assert repeats <= len(cells)-len(points)+2
    print('Bounded-degree order:', tuple(reversed(removed)), 'cells:',len(cells),
          'degree-four visits:',repeats)

    octahedron = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
    assert len(rich_planes(octahedron))==3
    oracle = run_path(str(Path(__file__).resolve().parents[1]/'obstruction/enumerate.py'))
    cells, compatible, interior, incidence = oracle['complex_data'](octahedron)
    meshes = list(oracle['triangulations'](compatible,interior,incidence))
    assert len(meshes)==3
    for mesh in meshes:
        tets = [set(cells[i]) for i in mesh]
        assert len(tets)==4 and all(sum(len(t&s)==3 for s in tets)==2 for t in tets)
    print('Regular octahedron: three rich planes; all three meshes have dual C4.')


if __name__=='__main__':
    main()
