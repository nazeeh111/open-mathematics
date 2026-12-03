"""Exact checks of three-join assembly and four-join shape recovery."""
from fractions import Fraction as F
from itertools import combinations

from port_chain import proper


def solve(rows):
    a = [[F(x) for x in row] for row in rows]
    for i in range(3):
        pivot = next(j for j in range(i, 3) if a[j][i])
        a[i], a[pivot] = a[pivot], a[i]
        a[i] = [x/a[i][i] for x in a[i]]
        for j in range(3):
            if i != j:
                a[j] = [x-a[j][i]*y for x,y in zip(a[j],a[i])]
    return [row[3] for row in a]


def three_joins(p, q, slopes):
    q = [(-y,x) for x,y in q]
    rows = [(h,-1,h*x-y,h*a-b) for (a,b),(x,y),h in zip(p,q,slopes)]
    u,v,s = solve(rows)
    assert s
    moved = [(u+s*x,v+s*y) for x,y in q]
    assert all(b-y == h*(a-x) for (x,y),(a,b),h in zip(p,moved,slopes))
    edges = list(combinations(range(3),2)) + list(combinations(range(3,6),2))
    assert proper(p+moved, edges + [(i,i+3) for i in range(3)])


def recover(p, q):
    b = F(q[1][1]-q[0][1], q[1][0]-q[0][0])
    c = q[0][1]-b*q[0][0]
    xs = []
    exceptional = 0
    for (x,y),(u,v) in zip(p,q):
        if x == u:
            xs.append(x)
        else:
            h = F(v-y,u-x)
            if h == b:
                assert y == b*x+c
                exceptional += 1
                xs.append(u)
            else:
                xs.append((y-h*x-c)/(b-h))
    assert xs == [x for x,_ in q]
    assert proper(p+q, [(0,1),(1,2),(2,3),(4,6),(6,5),(5,7)] +
                  [(i,i+4) for i in range(4)])
    return exceptional, tuple(F(xs[j]-xs[0],xs[2]-xs[0]) for j in (1,3))


def shore(abscissae, sign, height, scale):
    sites = [(x,0) for x in abscissae] + [(abscissae[-1],sign),(abscissae[0],sign)]
    offsets = [(0,0),(1,1),(3,5),(2,4)]
    points = [(scale*(x+sign*F(a,100)), height+scale*(y+sign*F(b,100)))
              for a,b in offsets for x,y in sites]
    edges = [(6*j+i,6*j+(i+1)%6) for j in range(4) for i in range(6)
             if j or i not in (0,2)]
    edges += [(6*j+i,6*((j+1)%4)+i) for i in range(6) for j in range(4)]
    return points, edges


def quartic(t, z):
    left, edges = shore((0,1,2,3), -1, 0, 1)
    right, other = shore((0,1,t,z), 1, 2*t-1, 2)
    points = left+right
    edges += [(u+24,v+24) for u,v in other]
    edges += [(0,24),(1,26),(2,25),(3,27)]
    assert len(points) == 48 and len(edges) == 96 and proper(points, edges)
    adjacency = [set() for _ in points]
    slopes = set()
    for i,j in edges:
        adjacency[i].add(j)
        adjacency[j].add(i)
        x,y = points[i]
        a,b = points[j]
        slopes.add(None if x == a else F(b-y,a-x))
    assert all(len(ns) == 4 for ns in adjacency)
    assert all(not adjacency[i].intersection(adjacency[j]) for i,j in edges)
    return slopes


if __name__ == "__main__":
    slopes = (2, 5, 7)
    three_joins([(0,0),(2,1),(1,4)], [(0,0),(3,1),(2,5)], slopes)
    three_joins([(1,-1),(0,2),(4,3)], [(1,2),(3,0),(0,-1)], slopes)
    p = [(i,0) for i in range(4)]
    for t,z in [(2,4),(3,7),(5,12)]:
        q = [(2*h,2*t-1) for h in (0,t,1,z)]
        assert recover(p,q) == (0,(t,z))
        # The first join lies in the child baseline y=x.
        q = [(10+h,10+h) for h in (0,t,1,z)]
        assert recover(p,q) == (1,(t,z))
    basis = {None, F(0), F(1), F(2)}
    assert quartic(F(3,2), 2) == basis
    assert quartic(3, 7) == basis | {F(5,11)}
    print("Both 48-vertex quartic assemblies passed, including the four-slope drawing.")
    print("Two three-join assemblies and six four-port recovery cases passed.")
