"""Construct the rational 50-vertex example from the certified integral anchors."""
import argparse
from fractions import Fraction
from itertools import combinations, permutations
import json
from math import gcd, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent


def subtract(x, y):
    return tuple(a-b for a,b in zip(x,y))


def cross(x, y):
    return tuple(x[(i+1)%3]*y[(i+2)%3] - x[(i+2)%3]*y[(i+1)%3] for i in range(3))


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def homogeneous(p):
    d = lcm(*(q.denominator for q in p))
    return (*[int(d*q) for q in p], d)


def plane(raw, f):
    a,b,c = (raw[i] for i in sorted(f))
    ab = [b[i]*a[3]-a[i]*b[3] for i in range(3)]
    ac = [c[i]*a[3]-a[i]*c[3] for i in range(3)]
    n = cross(ab, ac)
    row = (*[x*a[3] for x in n], -dot(n,a[:3]))
    divisor = gcd(*row)
    assert divisor != 0
    return tuple(q//divisor for q in row)


def modular_plane(points, f, modulus):
    a,b,c = (points[i] for i in sorted(f))
    n = cross(subtract(b,a), subtract(c,a))
    return tuple(v % modulus for v in (*n, -dot(n,a)))


def build(data):
    points = [tuple(map(Fraction,p)) for p in data['vertices']]
    rim = data['rim']
    top, bottom = data['apices']
    edges = list(zip(rim, rim[1:]+rim[:1]))
    facets = {frozenset((a,b,t)) for a,b in edges for t in (top,bottom)}
    cycle = [frozenset((a,b,top,bottom)) for a,b in edges]
    raw_points = list(map(homogeneous, points))
    modulus = 2**31 - 1
    def affine_residue(raw):
        inv = pow(raw[3], -1, modulus)
        return tuple(v % modulus * inv % modulus for v in raw[:3])
    residues = list(map(affine_residue,raw_points))
    triples = {frozenset(f): modular_plane(residues,f,modulus)
               for f in combinations(range(len(points)),3)}
    exact_planes = {f: plane(raw_points,f) for f in facets}
    assert all(dot(plane(raw_points,f),raw_points[v]) for f in triples
               for v in range(max(f)+1,len(points)))
    # Bound coordinate entries and all pairwise Euclidean distances of anchors.
    bound = 2+max(abs(int(q)) for p in points for q in p)
    diameter_bound = 4*bound
    radius = Fraction(1, 2**50 * bound**15)
    eps = radius**2 / (16*(diameter_bound+1))
    anchors = len(points)

    def stack(a,b,c):
        target = frozenset((a,b,c))
        assert target in facets
        outward = {}
        for f in facets:
            row = exact_planes[f]
            inside = next(i for i in range(len(points)) if i not in f)
            direction = -1 if dot(row,raw_points[inside]) > 0 else 1
            outward[f] = tuple(direction*q for q in row)
        normal = outward[target][:3]
        axis = max(range(3), key=lambda i: abs(normal[i]))
        n = tuple((1 if normal[axis]>0 else -1) if i==axis else 0 for i in range(3))
        ab = subtract(points[b],points[a])
        ac = subtract(points[c],points[a])
        w = tuple(x+y for x,y in zip(ab,ac))
        # Any sufficiently small step works. Start small enough for the cap radius.
        magnitude = 1 + sum(abs(q) for q in (*n,*ab,*w))
        ratio = magnitude/eps
        step = Fraction(1, 2**max(1,ratio.numerator.bit_length()-ratio.denominator.bit_length()+2))
        while True:
            p = tuple(x+step*i+step**2*j+step**3*k for x,i,j,k in zip(points[a],w,n,ab))
            raw = homogeneous(p)
            new_residue = (*affine_residue(raw),1)
            if (all((dot(row,raw)>0) == (f==target) for f,row in outward.items())
                    and all(dot(row,new_residue) % modulus or dot(plane(raw_points,f),raw)
                            for f,row in triples.items())):
                break
            step *= step
        assert sum(abs(x-y) for x,y in zip(p,points[a])) < eps
        v = len(points)
        points.append(p)
        raw_points.append(raw)
        residues.append(new_residue[:3])
        for i,j in combinations(range(v),2):
            f = frozenset((i,j,v))
            triples[f] = modular_plane(residues,f,modulus)
        for i in target:
            f = (target-{i}) | {v}
            exact_planes[f] = plane(raw_points,f)
        facets.remove(target)
        facets.update((target-{i})|{v} for i in target)
        idx, = [i for i,t in enumerate(cycle) if target <= t]
        tip, = cycle[idx]-target
        new = [(target-{i})|{v,tip} for i in sorted(target)]
        order = next(order for order in permutations(new)
                     if len(order[0]&cycle[idx-1])==3 and len(order[-1]&cycle[(idx+1)%len(cycle)])==3)
        cycle[idx:idx+1] = order
        return v

    caps = []
    for a,b in edges:
        first = stack(a,b,top)
        second = stack(a,first,top)
        caps.append(frozenset((a,first,second)))
    assert len(points)==anchors+2*len(rim)
    assert all(c in facets for c in caps) and len(set(cycle))==5*len(rim)
    assert all(len(a&b)==3 for a,b in zip(cycle,cycle[1:]+cycle[:1]))
    return dict(vertices=[[str(q) for q in p] for p in points], facets=sorted(map(sorted,facets)),
                cycle=list(map(sorted,cycle)), caps=list(map(sorted,caps)), radius=str(radius), epsilon=str(eps))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = build(json.loads((HERE/'anchors.json').read_text()))
    if args.output:
        args.output.write_text(json.dumps(result)+'\n')
    print(f"{len(result['vertices'])} vertices, {len(result['facets'])} hull facets, "
          f"{len(result['caps'])} protected triangles, {len(result['cycle'])} cells in the cycle")


if __name__ == '__main__':
    main()
