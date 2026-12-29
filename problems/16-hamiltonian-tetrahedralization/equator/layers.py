"""Signed polygon layers and exact overlap tests on vertex tetrahedralizations.

Points are integer homogeneous rows [X,Y,Z,W] with W positive.
Every mesh cell is a tuple of four distinct integer point indices.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd
import json
import sys


def determinant3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
          - a[1]*(b[0]*c[2]-b[2]*c[0])
          + a[2]*(b[0]*c[1]-b[1]*c[0]))


def plane(a,b,c):
    def omit(r,i):
        return r[:i]+r[i+1:]
    return tuple((-1)**(3-i)*determinant3(omit(a,i), omit(b,i), omit(c,i)) for i in range(4))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def det(points, indices):
    a,b,c,d = (points[i] for i in indices)
    return dot(plane(a,b,c), d)


def normalized(p):
    assert p[3] > 0
    g = gcd(*p)
    return tuple(z//g for z in p)


def sorted_tuple(*ids):
    return tuple(sorted(ids))


def edges(t):
    return combinations(sorted(t),2)


def faces(t):
    return combinations(sorted(t),3)


def opposite(t, f):
    v, = set(t)-set(f)
    return v


def face_owners(cells):
    owners = defaultdict(list)
    for t in cells:
        for f in faces(t):
            owners[f].append(t)
    assert all(1 <= len(u) <= 2 for u in owners.values())
    return owners


def exterior(cells):
    return {f for f, ab in face_owners(cells).items() if len(ab) == 1}


def strict_supports(points, boundary):
    for f in boundary:
        a,b,c,d = plane(*(points[i] for i in f))
        side = 0
        for i,(x,y,z,w) in enumerate(points):
            if i in f:
                continue
            t = a*x+b*y+c*z+d*w
            if not t or (side and (t>0)!=(side>0)):
                return False
            side=t
    return True


def check_boundary(points, boundary):
    n = len(points)
    assert set().union(*map(set,boundary)) == set(range(n))
    assert len(boundary) == 2*n-4 and strict_supports(points,boundary)
    count = Counter(e for f in boundary for e in edges(f))
    assert set(count.values()) == {2}
    nb = defaultdict(set)
    for a,b in count:
        nb[a].add(b)
        nb[b].add(a)
    assert min(len(x) for x in nb.values()) >= 4
    for a,b in count:
        assert len(nb[a]&nb[b]) == 2  # No separating triangle.


def check_mesh(points, cells, boundary, traversal=True):
    assert len(set(cells)) == len(cells)
    assert all(len(set(t)) == 4 and t == tuple(sorted(t)) for t in cells)
    assert exterior(cells) == boundary
    def volume(t,require_positive=True):
        d = abs(det(points,t))
        assert d > 0 or not require_positive
        return Fraction(d, points[t[0]][3]*points[t[1]][3]*points[t[2]][3]*points[t[3]][3])
    for f, owners in face_owners(cells).items():
        if len(owners) == 2:
            s,t = [det(points, f+(opposite(u,f),)) for u in owners]
            assert s*t < 0
    assert sum(map(volume,cells)) == sum(volume((*f,0),False) for f in boundary if 0 not in f)
    if traversal:
        assert all(len(set(u)&set(v))==3 for u,v in zip(cells,cells[1:]))


def circle_edges(order):
    return {sorted_tuple(a,b) for a,b in zip(order,order[1:]+order[:1])}


def middle_arcs(cells, boundary, order):
    """Return the list of interior edges whose link lies on one open arc."""
    exposed = {e for f in boundary for e in edges(f)}
    assert circle_edges(order) <= exposed
    pos = {v:i for i,v in enumerate(order)}
    links = defaultdict(set)
    for t in cells:
        for e in edges(t):
            if e not in exposed:
                links[e].update(set(t)-set(e))
    bad = []
    for e, link in links.items():
        a,b = sorted(map(pos.get,e))
        if len({a < pos[w] < b for w in link}) == 1:
            bad.append(e)
    return sorted(bad)


def layer_order(points, cells, order):
    """Topologically sort the signed face directions and replay all polygon flips."""
    pos = {v:i for i,v in enumerate(order)}
    n = len(points)
    assert len(order) == n and set(order) == set(range(n))
    owners = face_owners(cells)
    boundary = {f for f in owners if len(owners[f]) == 1}
    assert circle_edges(order) <= {e for f in boundary for e in edges(f)}
    below,above = defaultdict(set),defaultdict(set)
    X,Y = set(),set()
    after, degree = defaultdict(list),Counter()
    volumes = {t:det(points,t) for t in cells}
    assert all(volumes.values())
    for f, side in owners.items():
        a,b,c = map(pos.get,f)
        plus = (a<b)+(b<c)+(c<a)==2
        source,target = [],[]
        for t in side:
            j = t.index(opposite(t,f))
            # With homogeneous rows [x,y,z,1] a face (a,b,c)
            # is outward precisely when det(a,b,c,opposite)>0.
            outward = volumes[t]*(-1)**(3-j)>0
            if outward == plus:
                above[t].add(f)
                source.append(t)
            else:
                below[t].add(f)
                target.append(t)
        if len(side) == 2:
            u, = source
            v, = target
            after[u].append(v)
            degree[v] += 1
        elif target:
            X.add(f)
        else:
            Y.add(f)
    assert len(X) == len(Y) == n-2
    assert all(len(below[t]) == len(above[t]) == 2 for t in cells)
    queue = [t for t in cells if degree[t] == 0]
    for u in queue:
        for v in after[u]:
            degree[v] -= 1
            if degree[v] == 0:
                queue.append(v)
    if len(queue) != len(cells):
        return None
    current = X.copy()
    for t in queue:
        assert below[t] <= current
        assert not above[t] & current
        p,q,r,s = sorted(t,key=pos.get)
        a,b = below[t]
        assert set(a)&set(b) in ({p,r},{q,s})
        current -= below[t]
        current |= above[t]
    assert current == Y
    return dict(bottom=sorted(X), top=sorted(Y), flips=queue)



def grouped_order(points,pieces,order):
    """Test a prescribed partition for an order with one interval per piece.

    Each piece is a nonempty sequence of sorted cells. The union must already
    be known to be a mesh, and each individual piece must fill a convex body.
    Returns None on failure, else a list of (piece index, consecutive flips).
    """
    pieces = [list(piece) for piece in pieces]
    own = {t:i for i,piece in enumerate(pieces) for t in piece}
    assert all(pieces) and len(own)==sum(map(len,pieces))
    cells = list(own)
    path = layer_order(points,cells,order)
    if path is None:
        return None
    rank = {t:j for j,t in enumerate(path['flips'])}
    suborders = [[] for _ in pieces]
    for t in path['flips']:
        suborders[own[t]].append(t)
    after,degree = defaultdict(list),Counter()
    for pair in face_owners(cells).values():
        if len(pair)==2:
            u,v = sorted(pair,key=rank.get)
            a,b = own[u],own[v]
            if a!=b:
                after[a].append(b)
                degree[b] += 1
    queue = [i for i in range(len(pieces)) if not degree[i]]
    for i in queue:
        for j in after[i]:
            degree[j] -= 1
            if not degree[j]:
                queue.append(j)
    interested = defaultdict(list)
    traces = [[] for _ in pieces]
    for i,piece in enumerate(pieces):
        for v in set().union(*piece):
            interested[v].append(i)
    for v in order:
        for i in interested[v]:
            traces[i].append(v)
    eligible = True
    for piece,trace in zip(pieces,traces):
        boundary = {e for f in exterior(piece) for e in edges(f)}
        eligible &= circle_edges(trace)<=boundary
    assert eligible == (len(queue)==len(pieces))
    if not eligible:
        return None
    current = set(path['bottom'])
    for i in queue:
        for t in suborders[i]:
            local = set(faces(t))
            assert len(current&local)==2
            current ^= local
    assert current==set(path['top'])
    return [(i,suborders[i]) for i in queue]


def main():
    data = json.load(sys.stdin)
    points = data['points']
    cells = [tuple(sorted(t)) for t in data['cells']]
    order = data['equator']
    assert all(len(p)==4 and all(type(i)==int for i in p) and p[3]>0 for p in points)
    boundary = exterior(cells)
    check_mesh(points,cells,boundary,False)
    bad = middle_arcs(cells,boundary,order)
    path = layer_order(points,cells,order)
    assert (path is None) == bool(bad)
    print(json.dumps(dict(obstructing_edges=bad,layers=path)))


if __name__ == '__main__':
    main()
