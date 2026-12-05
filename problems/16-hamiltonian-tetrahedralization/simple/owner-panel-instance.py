"""Build a finite rational owner-panel hull and a cyclic tetrahedralization.

The default is a small construction control. A threshold-sized hull from
owner-packing-bound.py can be far too large to expand; this program builds
only the explicitly requested grid. JSON coordinates are exact rational strings.
"""
import argparse
import json
from fractions import Fraction as F
from itertools import combinations, permutations
from math import lcm
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
block = run_path(str(HERE / "owner-panels.py"))
cycles = run_path(str(HERE.parent / "factors" / "terminal-cycle.py"))
CAP = frozenset(range(3))


def difference(a, b):
    return tuple(x-y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def integers(points):
    assert all(isinstance(x, (int, F)) for point in points for x in point)
    scales = [lcm(*(F(p[j]).denominator for p in points)) for j in range(3)]
    return [tuple(int(scales[j]*x) for j, x in enumerate(p)) for p in points]


def strict_shell(points, faces):
    """Strictly supporting planes, evaluated with integer arithmetic."""
    verts = integers(points)
    for face in faces:
        a, b, c = [verts[i] for i in face]
        normal = cross(difference(b, a), difference(c, a))
        offset = dot(normal, a)
        k = next(i for i in range(len(verts)) if i not in face)
        side = 1 if dot(normal, verts[k]) > offset else -1
        if any(side*(dot(normal, v)-offset) <= 0 for i, v in enumerate(verts) if i not in face):
            return False
    return True


def mapped(cells, labels):
    return [frozenset(labels[i] for i in c) for c in cells]


def decorated_panel(n, depth=1):
    if depth < 1:
        raise ValueError("positive recursion depth required")
    points, fs, roof, cycle = block["panel"](n)
    tp, tf = block["template"]()
    cap = frozenset(tf[0])
    menu = cycles["options"](set(map(frozenset, tf)), cap)
    assert len(menu) >= 2
    shell = set(map(frozenset, fs))
    # Preserve the original template's ordered tuples for every affine map.
    # Each list tracks all leaf triangles inside one initial grid triangle.
    leaves = [[tri] for tri in roof]
    scales = []
    for level in range(depth):
        base, bump = list(points), [F(0)]*len(points)
        next_leaves = []
        for disk in leaves:
            children = []
            for tri in disk:
                a,b,c = [points[i] for i in tri]
                labels = dict(zip(tf[0],tri))
                for i,(x,y,h) in enumerate(tp):
                    foot = tuple(a[j]+x*(b[j]-a[j])+y*(c[j]-a[j]) for j in range(3))
                    if i in cap:
                        assert points[labels[i]] == foot
                    else:
                        labels[i] = len(base)
                        base.append(foot)
                        bump.append(h)
                shell.remove(frozenset(tri))
                patch = [tuple(labels[i] for i in f) for f in tf[1:]]
                shell.update(map(frozenset,patch))
                children.extend(patch)
                cycle = cycles["attach"](cycle, frozenset(tri),
                                         {k:mapped(v,labels) for k,v in menu.items()})
            assert len(children) == 37**(level+1)
            next_leaves.append(children)
        leaves = next_leaves
        scale = F(1)
        while True:
            points = [(x,y,z+scale*h) for (x,y,z),h in zip(base,bump)]
            if strict_shell(points,shell):
                break
            scale /= 2
        scales.append(scale)
        cycles["check"](cycle,shell)
    return points,shell,leaves,cycle,(scales[0] if depth == 1 else tuple(scales))


def host_cycle(points, seams):
    n = len(points)-3*len(seams)-2
    top = [(0,2+(i-1)%n,2+i) for i in range(n)]
    cycle = [frozenset((*t,1)) for t in top]
    for (a,b,c), seam in zip(top,seams):
        x,y,z = sorted(seam)
        for f, tip in [((a,b,c),x),((b,c,x),y),((c,x,y),z)]:
            cycles["stack"](cycle,frozenset(f),tip)
    return cycle


def place_panel(points, order, local, n):
    a,b,c = (points[i] for i in order)
    normal = cross(difference(b,a),difference(c,a))
    # Host vertex 1 is the lower bipyramid pole, strictly inside the support.
    if dot(normal,difference(points[1],a)) > 0:
        normal = tuple(-x for x in normal)
    normal_l1 = sum(map(abs,normal))
    assert normal_l1 > 0 and dot(normal,difference(points[1],a)) < 0
    H = max(p[2] for p in local)
    for x,y,z in local:
        # Chart vertices are n times (6,8),(-9,1),(1,-8).
        X,Y = F(x,n)-6,F(y,n)-8
        u,v = (-16*X+5*Y)/205,(7*X-15*Y)/205
        assert u >= 0 and v >= 0 and u+v <= 1
        foot = tuple(a[j]+u*(b[j]-a[j])+v*(c[j]-a[j]) for j in range(3))
        delta = tuple(F(z,H) * s/normal_l1 for s in normal)
        assert sum(map(abs,delta)) <= 1
        yield foot,delta


def oriented_mesh(points, cycle, shell):
    """Check opposite interior orientations and the total determinant volume."""
    xyz = integers(points)
    sides = {}
    mesh_volume = 0
    for cell in cycle:
        for tri in combinations(sorted(cell),3):
            a,b,c = (xyz[i] for i in tri)
            tip, = cell-set(tri)
            value = dot(cross(difference(b,a),difference(c,a)),difference(xyz[tip],a))
            assert value
            if tri in sides:
                assert sides[tri]*value < 0
            sides[tri] = value
        mesh_volume += abs(value)
    # Boundary cones from vertex zero cover the hull, with zero contribution
    # from incident facets. The same three coordinate scales apply to both sums.
    hull_volume = 0
    for face in shell:
        a,b,c = [xyz[i] for i in face]
        hull_volume += abs(dot(cross(difference(b,a),difference(c,a)),difference(xyz[0],a)))
    assert mesh_volume == hull_volume > 0


def build(k, n, max_displacement, depth=1, panel_count=None):
    if k < 2 or n < 1 or n%2 == 0 or max_displacement <= 0:
        raise ValueError("require k >= 2, positive odd N and positive displacement")
    host, original, seams = block["host"](k, panel_count)
    base, shell = list(host), set(map(frozenset,original))
    delta = [(0,0,0)]*len(host)
    cycle = host_cycle(host,seams)
    cycles["check"](cycle,shell)
    local, facets, patches, loop, flatten = decorated_panel(n,depth)
    panels = []
    for seam0 in seams:
        seam = frozenset(seam0)
        fresh = list(range(len(base), len(base)+len(local)-3))
        for order in permutations(seam0):
            labels = dict(enumerate((*order,*fresh)))
            splice = cycles["splice"](cycle,mapped(loop,labels),seam,True)
            if splice is not None:
                cycle = splice
                break
        else:
            raise AssertionError("no seam permutation compatible with the host cycle")
        for i,(foot,off) in enumerate(place_panel(host,order,local,n)):
            if i < 3:
                assert foot == host[order[i]] and not any(off)
            else:
                base.append(foot)
                delta.append(off)
        shell.remove(seam)
        shell.update(mapped(facets-{CAP},labels))
        panels.append(dict(seam=list(order), protected=[[sorted(f) for f in mapped(p,labels)] for p in patches]))
    # A positive L1 displacement bound implies the same Euclidean bound.
    thickness = F(1)
    while thickness > max_displacement:
        thickness /= 2
    while True:
        points = [tuple(x+thickness*y for x,y in zip(p,d)) for p,d in zip(base,delta)]
        if strict_shell(points,shell):
            break
        thickness /= 2
    cycles["check"](cycle,shell)
    oriented_mesh(points,cycle,shell)
    assert set().union(*shell) == set(range(len(points))) and len(shell)==2*len(points)-4
    result = dict(owners=k, side=n, max_displacement=str(max_displacement),
                panel_thickness=str(thickness), roof_flattening=str(flatten),
                vertices=[[str(v) for v in p] for p in points], facets=sorted(map(sorted,shell)),
                cycle=list(map(sorted,cycle)), panels=panels)
    if depth > 1:
        result.update(depth=depth, roof_flattening=list(map(str,flatten)))
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--owners", type=int, default=2)
    cli.add_argument("--side", type=int, default=1)
    cli.add_argument("--max-displacement", type=F, default=F(1))
    cli.add_argument("--depth", type=int, default=1, help="positive number of protected-disk substitutions")
    cli.add_argument("--panels", type=int, help="number of disjoint panels (at least k squared plus one)")
    cli.add_argument("--json", type=Path)
    args = cli.parse_args()
    data = build(args.owners,args.side,args.max_displacement,args.depth,args.panels)
    if args.json:
        args.json.write_text(json.dumps(data,separators=(",",":"))+"\n")
    print(f"{len(data['panels'])} panels, {len(data['vertices'])} vertices, {len(data['facets'])} strict facets, "
          f"{len(data['cycle'])} cells in the verified cycle; roof scale {data['roof_flattening']}, "
          f"panel thickness {data['panel_thickness']}.")
