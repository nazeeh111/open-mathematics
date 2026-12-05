"""Construct an all-realizations Hamiltonian mesh for the traceable-boundary example."""
import argparse
from collections import Counter
from itertools import combinations, pairwise
import json
from pathlib import Path
from runpy import run_path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'gluing'))
from assemble import splice
from family import stack
sys.path.insert(0, str(HERE.parent / "degree4"))
from deletion84 import local_path


def check(mesh, faces):
    assert len(mesh) == len(set(mesh)) and all(len(t)==4 for t in mesh)
    assert all(len(a & b)==3 for a,b in pairwise(mesh+mesh[:1]))
    owners = Counter(frozenset(f) for t in mesh for f in combinations(t,3))
    assert all(count in (1,2) for count in owners.values())
    assert {f for f,count in owners.items() if count==1} == set(faces)


def options(faces, cap):
    by_pair = {}
    for apex in sorted(set().union(*faces)):
        cells = [f | {apex} for f in sorted(faces,key=sorted) if apex not in f]
        owner, = [t for t in cells if cap <= t]
        cells.remove(owner)
        rows = tuple(tuple(j for j,g in enumerate(cells) if len(t & g)==3) for t in cells)
        contacts = [j for j,t in enumerate(cells) if len(t & owner)==3]
        for a,b in combinations(contacts,2):
            pair = frozenset((cap & cells[a], cap & cells[b]))
            assert len(pair)==2 and all(len(side)==2 for side in pair)
            if pair not in by_pair:
                route = local_path(rows,a,b)
                if route:
                    by_pair[pair] = [owner, *(cells[j] for j in route)]
    return by_pair


def attach(cycle, cap, candidates):
    assert len(candidates) >= 2
    for child in candidates.values():
        result = splice(cycle,child,cap,True)
        if result:
            return result
    raise AssertionError('two cap pairs must include a splice')


def verify_local_table():
    source = run_path(str(HERE/'traceable-boundary-example.py'))
    rows = [(source['terminal'](),17,(2,2,16)),
            (dict(enumerate(map(frozenset,source['TRANSIT']))),18,(2,4,4))]
    for sphere, facet, expected in rows:
        cap = sphere[facet]
        choices = options(set(sphere.values()),cap)
        sides = [frozenset(e) for e in combinations(sorted(cap),2)]
        for pair, apex in zip(combinations(sides,2),expected):
            assert all(apex in cell for cell in choices[frozenset(pair)])


def seed(data):
    facets = list(map(frozenset,data['facets']))
    shell = {frozenset(set(range(4))-{i}) for i in range(4)}
    for info in data['sites']:
        i = info['core_site']
        cap = frozenset(set(range(4))-{i})
        patch = {facets[j] for j in info['facet_map'].values()}
        candidates = options(patch | {cap},cap)
        assert len(candidates) >= (3 if i in (0,1) else 2)
        if i==0:
            cycle = list(next(iter(candidates.values())))
            stack(cycle,cap,i)
        else:
            cycle = attach(cycle,cap,candidates)
        shell.remove(cap)
        shell.update(patch)
        check(cycle,shell)
    assert shell == set(facets)
    return cycle,shell


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json',type=Path,help='save the labeled facets and cyclic tetrahedron order')
    args = parser.parse_args()
    verify_local_table()
    data = json.loads((HERE/'traceable-boundary-example.json').read_text())
    cycle,shell = seed(data)
    print('Seed:',len(set().union(*shell)),'vertices,',len(cycle),'cells in cycle')
    facets = list(map(frozenset,data['facets']))
    next_vertex = 66
    for index in sorted(data['cover']):
        cap = facets[index]
        pairs = list(zip(sorted(cap),range(next_vertex,next_vertex+3)))
        octa = {mask:frozenset(pair[(mask>>j)&1] for j,pair in enumerate(pairs))
                for mask in range(8)}
        assert octa[0]==cap
        candidates = options(set(octa.values()),cap)
        assert len(candidates)==3
        cycle = attach(cycle,cap,candidates)
        shell.remove(cap)
        shell.update(octa[mask] for mask in range(1,8))
        check(cycle,shell)
        for mask,tip in zip((1,2,4,7),range(next_vertex+3,next_vertex+7)):
            f = octa[mask]
            stack(cycle,f,tip)
            shell.remove(f)
            shell.update((f-{v})|{tip} for v in f)
            check(cycle,shell)
        next_vertex += 7
    assert next_vertex==283 and len(shell)==562
    print('Decorated hull:',next_vertex,'vertices,',len(cycle),'cells in cycle')
    result = {'facets':sorted(map(sorted,shell)), 'cycle':list(map(sorted,cycle))}
    stored = json.loads((HERE/'terminal-cycle.json').read_text())
    assert result == stored
    if args.json:
        args.json.write_text(json.dumps(result,separators=(',',':'))+'\n')


if __name__=='__main__':
    main()
