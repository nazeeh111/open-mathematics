"""Construct convex parallel rings by rational coordinates and check a belt traversal."""
from fractions import Fraction as F
from itertools import pairwise

RINGS = [(0,14,17,18), (0,13,19), (11,12,20,27), (6,10,21,22), (1,9,23)]


def normal(i):
    j = i % 15
    t = F(j, 15-j)
    sign = 1 if i < 15 else -1
    return sign*(1-t*t)/(1+t*t), sign*2*t/(1+t*t)


def polygon(row):
    def intersect(i, j):
        a,b = normal(i)
        c,d = normal(j)
        return (d-b)/(a*d-b*c), (a-c)/(a*d-b*c)
    assert max((j-i)%30 for i,j in pairwise(row+row[:1])) < 15
    return [intersect(i,j) for i,j in pairwise(row+row[:1])]


def supports(rows):
    raw = list(map(polygon, rows))
    size = 1 + max(abs(x)+abs(y) for poly in raw for x,y in poly)
    scale = 2*size
    gap = 1/(4*size*scale)
    heights = [sum((gap**k for k in range(i)),F(0)) for i in range(len(rows))]
    rings = [[(x/scale**i,y/scale**i) for x,y in poly] for i,poly in enumerate(raw)]
    faces = []
    for i,(a,b) in enumerate(pairwise(rows)):
        for j in sorted(set(a+b)):
            nx,ny = normal(j)
            values = [[nx*x+ny*y for x,y in row] for row in rings]
            h,k = max(values[i]), max(values[i+1])
            slope = (k-h)/(heights[i+1]-heights[i])
            face = set()
            for r,v in enumerate(values):
                bound = h+slope*(heights[r]-heights[i])
                assert max(v)<=bound
                if r not in (i,i+1):
                    assert max(v)<bound
                else:
                    exposed = {(r,t) for t,x in enumerate(v) if x==bound}
                    assert len(exposed)==1+int(j in rows[r])
                    face |= exposed
            faces.append(face)
    faces += [{(i,j) for j in range(len(rows[i]))} for i in (0,len(rows)-1)]
    # Supporting facets of a convex hull are connected by ridge adjacency.
    # Every edge of these facets has a second listed owner: in a strict convex
    # supporting polygon a side is identified by its two shared corners.
    for f in faces:
        assert sum(len(f&g)==2 for g in faces)==len(f)
    return [faces[-2], *faces[:-2], faces[-1]]


def trace(rows):
    available = set(rows[0])
    result = []
    for step,(a,b) in enumerate(pairwise(rows)):
        cycle = sorted(set(a+b))
        available = {v for j,v in enumerate(cycle) if v in b and
                     (cycle[j-1] in available or cycle[(j+1)%len(cycle)] in available
                      or (step>0 and v in available))}
        result.append(sorted(available))
    return result


if __name__ == '__main__':
    reverse = trace(RINGS[::-1])
    forward = trace(RINGS)
    assert forward == [[13,19],[12,20],[21],[]]
    assert reverse == [[6,10,22],[11,27],[0],[0]]
    mirrored = RINGS + RINGS[-2::-1]
    assert trace(mirrored)[3]==trace(mirrored[::-1])[3]==[]
    print('Five rings:', len(supports(RINGS)), 'true facets;', forward, 'forward;', reverse, 'reverse.')
    print('Nine rings:', len(supports(mirrored)), 'true facets; both end-to-end transfers stop at belt 4.')
    faces = supports(mirrored)
    path = [4,5,6,11,10,9,8,7,13,12,18,17,16,15,14,21,20,19,26,25,24,
            23,22,29,30,31,32,33,41,40,39,46,47,52,53,54,55,57,51,56,
            48,49,50,44,45,38,37,36,43,42,34,35,28,27]
    assert len(path)==len(set(path))==54
    assert set(path)=={i for i,f in enumerate(faces) if (0,0) not in f}
    assert all(len(faces[i]&faces[j])==2 for i,j in pairwise(path))
    print('Apex (0,0):', len(path), 'facets give', sum(len(faces[i])-2 for i in path), 'tetrahedra in a spanning path.')
