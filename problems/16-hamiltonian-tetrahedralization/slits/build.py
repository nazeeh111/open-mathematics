"""Construct a marked example from the first 42-node rotation in the catalogue."""
import json
from math import gcd
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'ladders'))
from examples import base, coordinates, det

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def case():
    s = base()
    root, target, apex = 10, 38, 23
    triangles = list(s.tri)
    rim = [3, 6, 10]
    flat = {12, 20}
    points = coordinates(triangles[:root]+triangles[root+1:], rim, flat)
    assert len(points) == apex+1
    caps = [[3, 10, apex], [6, 10, apex]]
    # Put two more vertices immediately beyond the indicated facets.
    # Take the barycenter of positive homogeneous representatives
    # in each facet and move slightly away from the opposite vertex.
    for r, cap in enumerate(caps):
        c, = set(rim)-set(cap)
        pole = points[c]
        center = [sum(points[i][j] for i in cap) for j in range(4)]
        for n in range(250):
            v = [(a << n) - b for a,b in zip(center, pole)]
            if v[-1] <= 0:
                continue
            d = gcd(*v)
            v = tuple(x//d for x in v)
            b = len(points)
            test = points+[v]
            guard = [t for i, t in enumerate(triangles) if i!=root]
            guard.append({3, 6, apex})
            if r==0:
                guard.append(set(caps[1]))
            if b > apex+1:
                prev = set(caps[0])
                guard.extend(prev-{i}|{b-1} for i in prev)
            if all(det(test,*sorted(t),b)*det(test,*sorted(t),next(
                   i for i in range(b) if i not in t and det(test,*sorted(t),i)))>0
                   for t in guard):
                points.append(v)
                break
        else:
            raise ValueError("stacking failed")
    order = [
        11,19,27,26,16,8,3,0,2,6,13,22,31,36,40,39,34,38,41,37,
        32,33,23,24,14,15,25,35,30,21,29,28,20,12,5,1,4,9,17,18
    ]
    assert set(order)==set(range(42))-{root,7}
    replacement = [[apex,4,5,9], [2,4,5,9], [apex,2,4,5]]
    visit = []
    for i in order:
        if i==8:
            visit.extend(replacement)
        else:
            visit.append([*sorted(triangles[i]),apex])
    host = [caps[0]+[24], rim+[apex], caps[1]+[25]]
    return dict(points=points, host=host, path=host[:1]+visit+host[-1:],
                root=root, target=target, slit=[3,1,8,18], order=order,
                flat=sorted(flat), loose=[[0,2],[15,11,16,19]])


if __name__ == "__main__":
    print(json.dumps(case(),indent=2))
