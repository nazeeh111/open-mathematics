"""Reconstruct the EFMU sphere and an integer-coordinate strictly convex lift."""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'nonham38m4.pc'
DIGEST = 'b5fb23cd10637afbca56339d83d31b2e79a3c64597d331bae410b732090f9dba'


def mckay_sphere():
    data = SOURCE.read_bytes()
    assert sha256(data).hexdigest() == DIGEST
    off = len(b'>>planar_code<<')
    assert data[off] == 38
    rotation = [list(data[off+1+4*i:off+4+4*i]) for i in range(38)]
    arc_face = {}
    for i, row in enumerate(rotation, start=1):
        for j in row:
            if (i, j) in arc_face:
                continue
            label = max(arc_face.values(), default=-1) + 1
            a, b = i, j
            while (a, b) not in arc_face:
                arc_face[a, b] = label
                after = rotation[b-1]
                a, b = b, after[(after.index(a)+1) % 3]
            assert (a, b) == (i, j)
    assert len(set(arc_face.values())) == 21
    return [tuple(arc_face[i, j] for j in row)
            for i, row in enumerate(rotation, start=1)], rotation


def make_sphere():
    patch, _ = mckay_sphere()
    facets, blocks = [], []
    next_id = 4
    for a in range(4):
        b, c = (a+1) % 4, (a+2) % 4
        v, w = next_id, next_id+1
        next_id += 2
        facets.extend([(a,b,w), (b,v,w), (b,c,v), (c,a,v)])
        mapping = dict(zip(patch[0], (a,v,w)))
        for j in range(21):
            if j not in mapping:
                mapping[j] = next_id
                next_id += 1
        block = [tuple(mapping[i] for i in tri) for tri in patch[1:]]
        blocks.append(block)
        facets.extend(block)
    assert next_id == 84 and len(facets) == 164
    return facets, blocks


def incidence(facets):
    edges = defaultdict(list)
    for i, tri in enumerate(facets):
        for e in combinations(tri, 2):
            edges[tuple(sorted(e))].append(i)
    assert all(len(v) == 2 for v in edges.values())
    return edges


def barycentric_embedding(facets, edges):
    outer = facets[0]
    positions = dict(zip(outer, [(F(0),F(0)), (F(1),F(0)), (F(0),F(1))]))
    interior = sorted(set().union(*facets) - set(outer))
    neighbors = defaultdict(list)
    for u,v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    # Integer Dirichlet Laplacian with the two boundary right-hand sides.
    mat = [[len(neighbors[i]) if j == i else -int(j in neighbors[i])
            for j in interior] + [int(t in neighbors[i]) for t in outer[1:]]
           for i in interior]
    n = len(interior)
    prev = 1
    for k in range(n-1):
        pivot = mat[k][k]
        for i in range(k+1,n):
            factor = mat[i][k]
            for j in range(k+1,n+2):
                mat[i][j] = (mat[i][j]*pivot-factor*mat[k][j]) // prev
            mat[i][k] = 0
        prev = pivot
    for k in reversed(range(n)):
        positions[interior[k]] = tuple(
            (F(mat[k][n+d]) - sum(mat[k][j]*positions[interior[j]][d]
                                   for j in range(k+1,n))) / mat[k][k] for d in range(2))
    return positions


def lift(facets, edges, xy):
    # Propagate affine planes, giving each internal edge unit equilibrium stress.
    planes = {1: (0,0,0)}
    queue = [1]
    while queue:
        i = queue.pop()
        for a,b,c in ((facets[i][k],facets[i][(k+1)%3],facets[i][(k+2)%3])
                      for k in range(3)):
            pair = edges[tuple(sorted((a,b)))]
            j = next(t for t in pair if t != i)
            if j == 0:
                continue
            ax,ay = xy[a]
            dx,dy = xy[b][0]-ax, xy[b][1]-ay
            side = dx*(xy[c][1]-ay) - dy*(xy[c][0]-ax)
            assert side
            s = 1 if side > 0 else -1
            old = planes[i]
            plane = old[0]+s*dy, old[1]-s*dx, old[2]+s*(dx*ay-dy*ax)
            if j in planes:
                assert planes[j] == plane
            else:
                planes[j] = plane
                queue.append(j)
    assert len(planes) == len(facets)-1
    heights = {}
    for i,(gx,gy,h) in planes.items():
        for v in facets[i]:
            value = gx*xy[v][0]+gy*xy[v][1]+h
            assert heights.get(v,value) == value
            heights[v] = value
    h0,h1,h2 = (heights[v] for v in facets[0])
    return [(x,y,heights[i]-h0-(h1-h0)*x-(h2-h0)*y)
            for i in range(len(xy)) for x,y in [xy[i]]]


def orient(a,b,c,d):
    u,v,w = [[p[j]-a[j] for j in range(3)] for p in (b,c,d)]
    return sum(u[j]*(v[(j+1)%3]*w[(j+2)%3]-v[(j+2)%3]*w[(j+1)%3])
               for j in range(3))


def supports(points, facets):
    for tri in facets:
        signs = [orient(*(points[t] for t in tri),p)
                 for i,p in enumerate(points) if i not in tri]
        if min(signs) <= 0 <= max(signs):
            return False
    return True


def main():
    facets, _ = make_sphere()
    edges = incidence(facets)
    xyz = lift(facets,edges,barycentric_embedding(facets, edges))
    # Choose the coarsest decimal grid passing strict exact supporting-plane tests.
    for digits in range(2,51):
        grid = [[round(q*10**digits) for q in row] for row in xyz]
        if supports(grid, facets):
            break
    else:
        raise ArithmeticError('no valid grid')
    result = {'vertices':grid,'facets':facets}
    (HERE/'polytope.json').write_text(json.dumps(result,indent=None)+'\n')
    print(f'{len(grid)} vertices, {len(facets)} strict hull facets; 10^{digits} grid')


if __name__ == '__main__':
    main()
