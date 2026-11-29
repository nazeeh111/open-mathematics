"""Exact checks for the incident-flip obstruction in jump.md."""
from collections import Counter
from fractions import Fraction
from itertools import combinations

points = [(0,0,10000), (0,0,-10000), (-3,-5,1), (1,-5,2),
          (1,5,4), (-3,5,8), (-6,0,16)]
apices = (0, 1)
rim = list(range(2, 7))
cells = [frozenset((*apices,rim[i],rim[(i+1)%5])) for i in range(5)]


def det(a,b,c,d):
    u,v,w = [[points[i][k]-points[a][k] for k in range(3)] for i in (b,c,d)]
    return sum(u[k]*(v[(k+1)%3]*w[(k+2)%3]-v[(k+2)%3]*w[(k+1)%3])
               for k in range(3))


def supports(tri):
    values = [det(*tri,i) for i in range(7) if i not in tri]
    return min(values) > 0 or max(values) < 0


def intersection_multiple(a,b,t):
    # Intersection of the projected segment AB and the line through O and t.
    def cross(u,v):
        return u[0]*v[1]-u[1]*v[0]
    u,v,w = (points[i][:2] for i in (a,b,t))
    step = (v[0]-u[0],v[1]-u[1])
    s = Fraction(-cross(u,w),cross(step,w))
    assert 0 < s < 1
    hit = tuple(p+s*q for p,q in zip(u,step))
    multiple = hit[0]/w[0]
    assert hit[1] == multiple*w[1]
    return multiple


assert all(det(*quad) != 0 for quad in combinations(range(7),4))
facets = {frozenset(f) for f in combinations(range(7),3) if supports(f)}
expected = {frozenset((v,rim[i],rim[(i+1)%5])) for v in apices for i in range(5)}
assert facets == expected
bound_edges = {frozenset(e) for f in facets for e in combinations(f,2)}
degree = Counter(frozenset(e) for cell in cells for e in combinations(cell,2))
assert {e:d for e,d in degree.items() if e not in bound_edges} == {frozenset(apices):5}

adj = [{j for j in range(5) if len(cells[i] & cells[j]) == 3} for i in range(5)]
assert adj == [{(i-1)%5,(i+1)%5} for i in range(5)]
walk = []
square_cycle = [0,2,4,1,3]
for i,j in zip(square_cycle,square_cycle[1:]+square_cycle[:1]):
    assert j not in adj[i]
    via, = adj[i] & adj[j]
    walk.extend([i,via])
assert walk == list(range(5))*2
for i in (1,2):
    assert intersection_multiple(rim[i-1],rim[i+1],rim[i]) == Fraction(-1,3)
print('7 extreme points, 35 noncoplanar quadruples, 10 triangular facets.')
print('The square cycle expands to two laps of the five-cell dual.')
print('Both faces of cell 1 fail the 2-to-3 test; the only interior edge has degree 5.')
