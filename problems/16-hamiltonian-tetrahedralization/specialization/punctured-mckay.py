"""A non-Hamiltonian cubic boundary with a punctured cycle and three eligible tips."""
from itertools import pairwise
from pathlib import Path
from runpy import run_path
import json
import sys

root = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(root/'degree4'),str(root/'hard-instance')]
from deletion84 import local_path
from generate import orient


def main():
    data = json.loads((root/'hard-instance/polytope.json').read_text())
    pieces = run_path(str(root/'gluing/assemble.py'))['read_pieces'](
        [frozenset(f) for f in data['facets']])[1]
    fs = sorted(pieces[0][0],key=sorted)
    points = data['vertices']
    labels = set().union(*fs)
    def det(vs):
        return orient(*(points[i] for i in vs))
    for g in fs:
        sides = [det([*sorted(g),v]) for v in labels-g]
        assert max(sides)<0 or min(sides)>0
    def rows(faces):
        return tuple(tuple(i for i,t in enumerate(faces) if len(t&g)==2) for g in faces)
    run_path(str(root/'hard-instance/verify.py'))['verify_nonham'](
        [[j+1 for j in row] for row in rows(fs)])
    successes = 0
    for f in fs:
        disk = [t for t in fs if t!=f]
        adj = rows(disk)
        start = next(i for i,t in enumerate(disk) if len(t&f)==2)
        # Both remaining edges of this degree-two start are forced in a cycle.
        path = local_path(adj,start,adj[start][0])
        if path is None:
            continue
        cycle = [disk[i] for i in path]
        assert len(set(cycle))==len(cycle)==37 and set(cycle)==set(disk)
        assert all(len(g&h)==2 for g,h in pairwise(cycle+[cycle[0]]))
        successes+=1
        if f!=frozenset((0,6,9)):
            continue
        neighbors = [g for g in fs if len(f&g)==2]
        tips = {next(iter(g-f)) for g in neighbors}
        assert tips=={4,8,11}
        for q in tips:
            # A single block of facets containing q leaves a single spanning path.
            assert sum(q in g and q not in h for g,h in pairwise(cycle+[cycle[0]]))==1
        arcs=[]
        for q in sorted(tips):
            for g in neighbors:
                v, = g-f
                if v==q:
                    continue
                a, = f-g
                tri = [q,*sorted(g&f)]
                weights = [det([a,v,tri[i],tri[(i+1)%3]]) for i in range(3)]
                if min(weights)>0 or max(weights)<0:
                    assert det([*tri,a])*det([*tri,v])<0
                    arcs.append((q,v))
        assert len(arcs)==3 and all(((q,v) in arcs)!=((v,q) in arcs)
                                    for q in tips for v in tips if q!=v)
        print('Facet 0-6-9 has three tip blocks; strict flips:',arcs)
    assert successes==24
    print('24 of 38 facet deletions have a Hamiltonian boundary cycle.')


if __name__=='__main__':
    main()
