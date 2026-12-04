"""Construct rational chains and check their small and large convex hulls."""
import argparse
from fractions import Fraction
from itertools import combinations
import json
from math import gcd, lcm
from pathlib import Path
from runpy import run_path

unit = run_path(str(Path(__file__).with_name("frozen.py")))
orient = unit["enumerator"]["orient"]
base = unit["points"]
base_hulls = [unit["hull"](tuple(k for k in base if k != "x")), unit["hull"](tuple(base))]
spacer = dict(zip("qabz", [(0,0,0),(1,0,0),(0,1,0),(0,0,1)]))
simplex = {frozenset(f) for f in combinations(spacer,3)}


def supports(points, faces):
    for face in faces:
        f = sorted(face)
        side = [orient(*(points[v] for v in [*f, j])) for j in points if j not in face]
        if not (min(side) > 0 or max(side) < 0):
            return False
    return True


def join(points, old_faces, full_faces, port, child, hulls, inlet, prefix):
    # Match ordered seam corners, and move every other child point a short
    # distance past the seam using a projectivity with positive denominator.
    src = [child[i] for i in inlet]
    ref = next(p for i,p in child.items() if i not in inlet)
    den = orient(*src, ref)
    target = [points[i] for i in port]
    back = next(v for k,v in points.items() if k not in port)
    normal = [target[0][i]-back[i] for i in range(3)]
    names = {c: prefix+c for c in child} | dict(zip(inlet, port))
    coeff = {}
    for c,p in child.items():
        if c in inlet:
            continue
        h = Fraction(orient(*src,p), den)
        assert h > 0
        bary = [Fraction(orient(*(src[:i]+[p]+src[i+1:]), ref), den) for i in range(3)]
        bary[0] += h
        assert sum(bary) == 1
        coeff[names[c]] = (bary,h)
    joined = []
    for prev, faces in zip((old_faces,full_faces),hulls):
        mapped = {frozenset(names[i] for i in face) for face in faces}
        joined.append((prev | mapped) - {frozenset(port)})
    scale = 1
    while True:
        both = points.copy()
        for c,(b,h) in coeff.items():
            both[c] = tuple((sum((b[i]+scale*h/3)*target[i][j] for i in range(3))
                             +h*normal[j])/(1+scale*h) for j in range(3))
        old = {v:p for v,p in both.items() if not v.endswith('x')}
        if supports(old, joined[0]) and supports(both, joined[1]):
            return both, joined, names
        scale *= 2


def homogeneous(p):
    coord = list(map(Fraction,p))
    d = lcm(*(x.denominator for x in coord))
    raw = [int(x*d) for x in coord]+[d]
    g = gcd(*raw)
    return tuple(x//g for x in raw)


def sign4(a,b,c,d):
    # Positive weights preserve affine orientation.
    xyz = [[v[i]*a[3]-a[i]*v[3] for i in range(3)] for v in (b,c,d)]
    val = orient((0,0,0),*xyz)
    return (val>0)-(val<0)


def general_position(points):
    ids = list(points)
    orig = [homogeneous(points[i]) for i in ids]
    quads = list(combinations(range(len(ids)),4))
    signs = [sign4(*(orig[j] for j in q)) for q in quads]
    if all(signs):
        return points
    denominator = 256
    while True:
        moved = {v:tuple(Fraction(c)+Fraction((i+1)**(j+1),denominator)
                         for j,c in enumerate(points[v])) for i,v in enumerate(ids)}
        lifted = [homogeneous(moved[i]) for i in ids]
        if all((s := sign4(*(lifted[j] for j in q))) != 0 and (d == 0 or d == s)
               for q,d in zip(quads,signs)):
            return moved
        denominator *= denominator


def chain(k):
    assert k >= 1
    pts, faces = dict(base), base_hulls.copy()
    labels = [{v:v for v in base}]
    triangles = []
    port = ['q','t','w']
    for j in range(1,k):
        pts, faces, ns = join(pts,*faces,port,spacer,(simplex,simplex),'qab',f's{j}_')
        triangles.append(frozenset(ns.values()))
        port = [ns[v] for v in 'qbz']
        pts, faces, ns = join(pts,*faces,port,base,base_hulls,'q2h',f'b{j}_')
        labels.append(ns)
        port = [ns[v] for v in 'qtw']
    pts = general_position(pts)
    assert len(pts) == 8*k+2
    for use_new, fs in enumerate(faces):
        hull_points = {v:p for v,p in pts.items() if use_new or not v.endswith('x')}
        assert len(fs) == 2*len(hull_points)-4 and supports(hull_points, fs)
    for ns in labels:
        ratios = set()
        for four in combinations(base,4):
            src = orient(*(base[z] for z in four))
            dst = orient(*(pts[ns[z]] for z in four))
            assert src and dst
            ratios.add((src>0) == (dst>0))
        assert len(ratios) == 1
    paths = [unit['old_path'],
             '12hq 012q 012x 023x 034x 0234 024q 04qt 01qt 1qtw'.split(),
             '12hq 12qx 23qx 234q 34qx 04qx 01qx 014q 014t 14qt 1qtw'.split()]
    def relabel(tet, names):
        return frozenset(names[v] for v in tet)
    fixed = {relabel(tet,ns) for ns in labels for tet in unit['fixed']}
    cone_patch = [*unit['fixed'], '01qx','12qx','23qx','34qx','04qx']
    new_cone = set(triangles) | {relabel(t,ns) for ns in labels for t in cone_patch}
    assert new_cone == {f|{'q'} for f in faces[1] if 'q' not in f}
    for j,path in enumerate(paths):
        cells = []
        for i,ns in enumerate(labels):
            if i:
                cells.append(triangles[i-1])
            cells.extend(frozenset(ns[v] for v in tet) for tet in path)
        assert len(cells) == len(set(cells)) and all(len(x&y)==3 for x,y in zip(cells,cells[1:]))
        assert len(fixed-set(cells)) == (0,k,2*k)[j]
        if j == 0:
            assert set(cells) == {f|{'q'} for f in faces[0] if 'q' not in f}
    return pts


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('copies',nargs='?',type=int,default=2)
    parser.add_argument('--json',action='store_true',help='output homogeneous integer coordinates')
    args = parser.parse_args()
    points = chain(args.copies)
    if args.json:
        print(json.dumps({i:homogeneous(p) for i,p in points.items()}))
    else:
        print(f'{args.copies} copies, {len(points)} vertices, hull supports and three marked paths verified')
