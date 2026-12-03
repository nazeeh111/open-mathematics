"""Exact repeated local truncations of a harmonic drawing of a four-star."""
from itertools import combinations
from fractions import Fraction
from math import gcd


def difference(p, q):
    return (p[0]-q[0], p[1]-q[1])


def slope(vector):
    x,y = vector
    return Fraction(y,x) if x else None


def proper(points, edges):
    if len(set(points.values())) != len(points):
        return False
    for a,b in edges:
        dx,dy = difference(points[b],points[a])
        for w,p in points.items():
            if w in (a,b):
                continue
            h,z = difference(p,points[a])
            if h*dy == z*dx and h*(h-dx)+z*(z-dy) <= 0:
                return False
    return True


def main():
    # Four original outward rays; these rational offsets have no collinear triple.
    points = {0:(0,0),1:(6,0),2:(0,6),3:(-6,-6),4:(6,-6)}
    edges = {(0,i) for i in range(1,5)}
    # Virtual siblings are stored as displacement vectors keyed by current neighbor.
    templates = {}
    palette = {slope(difference(points[i], points[0])) for i in range(1,5)}
    for v in (0,5,6,9,13,7,8):
        near = sorted(b if a==v else a for a,b in edges if v in (a,b))
        if v in templates:
            offsets = templates[v]
        else:
            offsets = {}
            for u in near:
                x,y = difference(points[u], points[v])
                g = gcd(abs(x),abs(y))
                offsets[u] = (x//g,y//g)
            palette.update(slope(difference(a,b)) for a,b in combinations(offsets.values(),2))
        slots = dict(zip(near,range(max(points)+1,max(points)+5)))
        new_edges = {e for e in edges if v not in e}
        new_edges.update(tuple(sorted((u,slots[u]))) for u in near)
        new_edges.update(combinations(slots.values(),2))
        t = Fraction(1,2)
        while True:
            nxt = {u:p for u,p in points.items() if u!=v}
            for u,c in slots.items():
                nxt[c] = tuple(x+t*y for x,y in zip(points[v],offsets[u]))
            short = all(sum(z*z for z in difference(nxt[c],points[v])) <
                        sum(z*z for z in difference(points[u],points[v]))
                        for u,c in slots.items())
            if short and proper(nxt,new_edges):
                break
            t /= 2
        for u,c in slots.items():
            if u in templates:
                templates[u][c] = templates[u].pop(v)
            templates[c] = {slots[w]:difference(nxt[slots[w]],nxt[c]) for w in near if w!=u}
            templates[c][u] = (0,0)
        points,edges = nxt,new_edges
        assert all(slope(difference(points[a],points[b])) in palette for a,b in edges)
    print(f'Checked seven successive replacements, {len(points)} vertices and {len(palette)} available directions.')


if __name__=='__main__':
    main()
