"""Exact fixed-placement controls for four-segment path insertion."""
from fractions import Fraction as F
from itertools import product

S = [(1, 0), (0, 1), (1, 1)]


def delta(a, b):
    return (a[0]-b[0], a[1]-b[1])


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def step(a, d, t):
    return (a[0]+d[0]*t, a[1]+d[1]*t)


def clear(points, edges):
    if len(points) != len(set(points)):
        return False
    for i, j in edges:
        v = delta(points[j], points[i])
        if all(det(v, d) for d in S):
            return False
        for k, p in enumerate(points):
            if k in (i, j):
                continue
            a, b = delta(p, points[i]), delta(p, points[j])
            if det(a, v) == 0 and sum(x*y for x,y in zip(a,b)) <= 0:
                return False
    return True


def insert(points, edges, u, v, d, e, r, s):
    n = len(points)
    links = edges + [(u,n),(n,n+1),(n+1,n+2),(n+2,v)]
    for i,j in product(range(1,25), repeat=2):
        a = step(points[u], d, F(1,i+2))
        b = step(points[v], e, F(1,j+2))
        z = step(a, r, F(det(delta(b,a), s), det(r,s)))
        result = points + [a,z,b]
        if clear(result, links):
            return result, links
    raise AssertionError('No fixture parameters found')


if __name__ == '__main__':
    u, v = (0,0), (10,4)
    points = [u,v] + [step(w,d,t) for w in (u,v) for d in S for t in (-1,1)]
    # Bounds for each stub forced inside its first blocker. Linear forms
    # attain their extreme values over each closed stub at its endpoints.
    for d,e in product(S, repeat=2):
        for normal in [(0,1),(1,0),(1,-1)]:
            values = []
            for i,j in product((-1,1), repeat=2):
                x,y = delta(step(v,e,j), step(u,d,i))
                values.append(normal[0]*x+normal[1]*y)
            assert min(values)>0 or max(values)<0
    points, edges = insert(points, [], 0,1, S[0],S[0],S[1],S[2])
    points, edges = insert(points, edges, 0,1, S[1],S[2],S[2],S[1])
    points, edges = insert(points, edges, 0,0, (-1,0),(0,-1),S[1],S[2])
    print(f'Checked the three-segment obstruction and {len(edges)} edges after three insertions.')
