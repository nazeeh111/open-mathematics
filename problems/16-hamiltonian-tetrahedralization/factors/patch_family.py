"""Build a sharp k-2-flip path from the bottom pole of the k-patch hull."""
import argparse
import json
from itertools import pairwise
from pathlib import Path
import sys

from midpoint_flip import PATCH, PROBLEM, certify_patch, check, orient

sys.path.insert(0, str(PROBLEM / 'gluing'))
from family import build

# Patch entries 0..36 correspond to facets 45..81 of the reference copy.
# The final four entries are the collar triangles A, B, D, E.
END_A = [37,38,39,40,2,6,1,5,4,0,3,7,12,11,15,18,14,10,9,8,13,16,17,21,24,29,28,23,20,19,22,26,25,31,30,34,36,33,27,32,35]
END_B = [38,37,0,3,7,2,40,39,1,6,11,12,13,8,9,4,5,10,14,17,16,20,19,15,18,22,26,25,21,24,29,28,23,27,32,35,31,30,34,36,33]


def sector(ref, k, i):
    a, b = 2+i, 2+(i+1) % k
    u, w = k+2+2*i, k+3+2*i
    labels = dict(zip((1,24,25), (a,u,w)))
    labels.update({v: 3*k+2+18*i+v-26 for v in range(26,44)})
    region = [frozenset(labels[v] for v in ref[j]) for j in sorted(PATCH)]
    region.extend(frozenset(f) for f in ((0,a,u),(0,b,u),(b,u,w),(a,b,w)))
    return region


def validate_order(rows):
    assert len(set(rows)) == len(rows) and all(len(a & b) == 3 for a,b in pairwise(rows))


def bottom_path(k, points=None):
    hull, _ = build(k)
    data = json.loads((PROBLEM/'hard-instance/polytope.json').read_text())
    ref = list(map(frozenset, data['facets']))
    paths, options = certify_patch(ref)[45,47]
    pole = frozenset([1])
    original = {f | pole for f in hull if not pole <= f}
    expected = set(original)
    path = []
    for i in range(k):
        region = sector(ref, k, i)
        assert set(region) <= hull
        cells = [f | pole for f in region]
        if i in (0,k-1):
            order = reversed(END_B) if i == 0 else END_A
            path.extend(cells[j] for j in order)
            continue
        # Start at A, visit the patch from its av edge to its aw edge,
        # then take E,D,B. Try every candidate if coordinates are supplied.
        for leaf, host in options.values():
            local = [37] + [j-45 for j in paths[leaf]] + [40,39,38]
            s = local.index(host-45)
            F, G = region[host-45], region[leaf-45]
            e = F & G
            p, = F-G
            q, = G-F
            x, = e & region[local[s-1]]
            y, = e & region[local[s+1]]
            assert x != y
            if points is not None:
                signs = [orient(points[p], points[q], points[a], points[b])
                         for a,b in ((1,x),(x,y),(y,1))]
                if min(signs) <= 0 <= max(signs):
                    continue
            replacement = [frozenset(t) for t in ((1,p,q,x),(p,q,x,y),(1,p,q,y))]
            expected.difference_update((F | pole, G | pole))
            expected.update(replacement)
            path.extend([cells[j] for j in local[:s]] + replacement
                        + [cells[j] for j in local[s+1:]])
            break
        else:
            raise ValueError("no legal patch flip")
    validate_order(path)
    assert set(path) == expected and len(path) == len(original) + k-2
    if points is not None:
        check(points, list(map(sorted,hull)), list(map(sorted,path)))
    return path


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int, nargs='?', default=4)
    parser.add_argument('--realization', type=Path, help='labeled integer realization from weight_family.py')
    parser.add_argument('--output', type=Path, help='save a geometrically checked path')
    args = parser.parse_args()
    points = None
    if args.realization:
        points = json.loads(args.realization.read_text())['vertices']
        assert len(points) == 21*args.k+2
    if args.output and points is None:
        parser.error('--output requires --realization')
    path = bottom_path(args.k, points)
    if args.output:
        args.output.write_text(json.dumps(list(map(sorted,path)))+'\n')
    print(json.dumps(dict(patches=args.k, vertices=21*args.k+2, flips=args.k-2,
                          cells=len(path), coordinates_checked=points is not None)))
