"""Exact repair cost for a puncture with all three five-sector corners blocked."""
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from operator import xor
from pathlib import Path
from runpy import run_path

data = run_path(str(Path(__file__).with_name('three-locked.py')))
points, facet_set, cone = data['POINTS'], data['facets'], data['cone']
path_in_dual, orient = data['path_in_dual'], data['orient']
cell = frozenset


def volume(t):
    return abs(orient(*(points[v] for v in sorted(t))))


def flips(mesh):
    # Any two-to-three or three-to-two move in GP uses five vertices. On a
    # five-point circuit the two full-dimensional fillings have equal volume.
    for n in (2,3):
        for chosen in combinations(mesh,n):
            support = cell.union(*chosen)
            if len(support)!=5:
                continue
            old = set(chosen)
            new = {support-{v} for v in support}-old
            if sum(map(volume,old))==sum(map(volume,new)):
                yield old,new


def fillings(labels, caps):
    tet, comp, inner, inc = data['complex_data']([points[i] for i in labels])
    tets = [cell(labels[i] for i in t) for t in tet]
    fixed = [tets.index(c) for c in caps]
    assert all(j in comp[i] for i,j in combinations(fixed,2))
    def search(used,available,open_faces):
        if not open_faces:
            yield frozenset(tets[i] for i in used)
            return
        options = min((available & inc[f] for f in sorted(open_faces)),key=len)
        for j in sorted(options):
            yield from search(used+[j],available&comp[j],open_faces^inner[j])
    yield from search([],set.intersection(*(comp[i] for i in fixed)),
                      reduce(xor,(inner[i] for i in fixed),set()))


def between_leaves(mesh):
    cells = sorted(mesh,key=sorted)
    n = len(cells)
    rows = [sum(1<<j for j,t in enumerate(cells) if len(c&t)==3) for c in cells]
    start,end = (cells.index(cell(s)) for s in ('uXlt','uZrt'))
    assert rows[start].bit_count()==rows[end].bit_count()==1

    @cache
    def visit(i,left):
        if i==end:
            return not left
        choices = rows[i]&left
        while choices:
            bit = choices & -choices
            if visit(bit.bit_length()-1,left^bit):
                return True
            choices ^= bit
        return False
    return visit(start,((1<<n)-1)^(1<<start))


def main():
    start = cone(facet_set(points),'u')
    region = {t for t in start if t&set('abc')}
    exterior = start-region
    labels = 'uabcXYZABC'
    mini = cone(facet_set(labels),'u')
    caps = set(map(cell,['uAXZ','uBXY','uCYZ']))
    assert caps <= mini and mini-caps == region and len(region) == 10 and len(exterior)==6
    meshes = list(fillings(labels,caps))
    assert len(set(meshes))==len(meshes)==1375
    losses = Counter()
    for m in meshes:
        if between_leaves(m|exterior):
            losses[len(region-m)]+=1
    assert sum(losses.values())==411 and min(losses)==3
    successes = Counter()
    for old,new in flips(start):
        path = path_in_dual(list((start-old)|new))
        successes[len(old),bool(old&exterior),bool(path)] += 1
    assert successes[2,True,True]==2
    assert not successes[2,False,True] and not sum(
        n for (size,outside,ok),n in successes.items() if size==3 and ok)
    repaired = start
    for removed,added in [('uabX uaXA','uabA ubXA abXA'),('ubXA ubXB','bXAB ubAB uXAB')]:
        old,new = (set(map(cell,s.split())) for s in (removed,added))
        assert (old,new) in list(flips(repaired)) and not old&exterior
        repaired=(repaired-old)|new
    path=path_in_dual(list(repaired))
    assert path and len(path)==18 and len(region-repaired)==3
    data['path_check'](path,repaired,3)
    print('1375 fillings with the six exterior cells retained; 411 Hamiltonian.')
    print('Minimum old cells omitted: 3. Flip distance: 2 with fixed exterior, 1 without.')
    print('Two-flip path:', ' '.join(''.join(sorted(c)) for c in path))


if __name__=='__main__':
    main()
