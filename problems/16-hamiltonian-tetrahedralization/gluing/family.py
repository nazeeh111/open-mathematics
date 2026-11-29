"""Build a dual Hamiltonian cycle and the disjoint attachment seams for k >= 4."""
import argparse
from itertools import permutations
import json
from pathlib import Path

from assemble import pulling_orders, read_pieces, splice

HERE = Path(__file__).resolve().parent


def cells_form_cycle(cells):
    return len(cells) == len(set(cells)) and all(
        len(a & b) == 3 for a, b in zip(cells, cells[1:] + cells[:1])
    )


def stack(cycle, face, tip):
    i, = (i for i, c in enumerate(cycle) if face <= c)
    opposite = cycle[i] - face
    new = [(face - {a}) | opposite | {tip} for a in sorted(face)]
    for order in permutations(new):
        if len(order[0] & cycle[i-1]) == 3 and len(order[-1] & cycle[(i+1) % len(cycle)]) == 3:
            cycle[i:i+1] = order
            return
    raise ValueError("degree-three restoration failed")


def build(k):
    if k < 4:
        raise ValueError("at least four attachments required")
    # Vertices 0,1 are apices; vertices 2,...,k+1 form the rim.
    edges = [(2+i, 2+(i+1) % k) for i in range(k)]
    facets = {frozenset((a,b,t)) for a,b in edges for t in (0,1)}
    cycle = [frozenset((0,1,a,b)) for a,b in edges]
    seams = []
    next_vertex = k+2
    for a,b in edges:
        v,w = next_vertex, next_vertex+1
        next_vertex += 2
        for face,tip in ((frozenset((a,b,0)),v), (frozenset((a,b,v)),w)):
            stack(cycle, face, tip)
            facets.remove(face)
            facets.update(face - {s} | {tip} for s in face)
        seams.append(frozenset((a,v,w)))

    boundary = json.loads((HERE.parent/'hard-instance/polytope.json').read_text())['facets']
    _, pieces = read_pieces(list(map(frozenset,boundary)))
    patch, interface = pieces[0]
    interior = sorted(frozenset.union(*patch) - interface)
    options = {}
    for loop in pulling_orders(patch, True):
        i, = (i for i, t in enumerate(loop) if interface <= t)
        pair = frozenset((interface & loop[i-1], interface & loop[(i+1) % len(loop)]))
        options.setdefault(pair, loop)
    assert len(options) >= 2
    for seam in seams:
        labels = dict(zip(sorted(interface), sorted(seam)))
        labels.update(zip(interior, range(next_vertex, next_vertex+len(interior))))
        next_vertex += len(interior)
        def mapped(s):
            return frozenset(labels[v] for v in s)
        facets.remove(seam)
        facets.update(mapped(f) for f in patch if f != interface)
        for loop in options.values():
            result = splice(cycle, list(map(mapped,loop)), seam, True)
            if result:
                cycle = result
                break
        else:
            raise ValueError("no compatible cycle found")
    assert next_vertex == 21*k+2 and len(facets) == 2*next_vertex-4
    assert cells_form_cycle(cycle)
    return facets, cycle


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int)
    parser.add_argument('--json', type=Path, help='write boundary facets and tetrahedra in cycle order')
    args = parser.parse_args()
    facets, cycle = build(args.k)
    if args.json:
        args.json.write_text(json.dumps(dict(facets=sorted(sorted(f) for f in facets),
                                             cycle=[sorted(t) for t in cycle]))+'\n')
    print(f"{21*args.k+2} vertices, {len(facets)} triangular facets, {len(cycle)} tetrahedra in cycle; "
          f"every pulling path cover requires at least {args.k//2} paths")
