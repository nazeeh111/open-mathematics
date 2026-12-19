"""Construct and replay exact integer pentagonal patches on simplicial cores."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import argparse
import json
from pathlib import Path
from runpy import run_path

from graph import from_facets, cycle, pairs, edge

if not __debug__:
    raise RuntimeError("assertions required")

HERE = Path(__file__).resolve().parent
PAT = json.loads((HERE / "patch.json").read_text())


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def cross(x, y):
    a, b, c = x
    r, s, t = y
    return b*t-c*s, c*r-a*t, a*s-b*r


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def plane(P, f):
    x, y, z = (P[v] for v in f)
    w = cross(sub(y, x), sub(z, x))
    return w, dot(w, x)


def det(P, t):
    w, c = plane(P, t[:3])
    return dot(w, P[t[3]])-c


def check_patch():
    F = PAT["faces"]
    D = [f for f in F if 0 not in f]
    assert len(F) == 23 and len(D) == 20
    T = {frozenset(f) for f in F}
    assert len(T) == len(F)
    side = {(a, b) for t in F for a, b in zip(t, t[1:]+t[:1])}
    rim = {(i, (i+1) % 5) for i in range(5)}
    assert len(side) == 3*len(T) and side-{(b, a) for a, b in side} == rim
    nb = [set() for _ in range(15)]
    for u, v in side:
        nb[u].add(v)
        nb[v].add(u)
    assert min(map(len, nb[5:])) >= 5
    for i, j in combinations(range(15), 2):
        if j in nb[i]:
            assert all(frozenset([i, j, k]) in T for k in nb[i] & nb[j])
            if j < 5:
                assert (i, j) in rim or (j, i) in rim
        else:
            common = nb[i] & nb[j]
            if j < 5:
                assert not common-set(range(5))
            assert all(x in nb[y] for x, y in combinations(common, 2))
    for a, b in combinations(range(3), 2):
        order = PAT["paths"][str(a)+str(b)]
        assert sorted(order) == list(range(20))
        assert {a+1, a+2} <= set(D[order[0]])
        assert {b+1, b+2} <= set(D[order[-1]])
        assert all(len(set(D[i]) & set(D[j])) == 2 for i, j in zip(order, order[1:]))
    for flat in (False, True):
        P = [p[:] for p in PAT["points"]]
        P[14][2] += flat
        nonincident = [-det(P, f+[v]) for f in F for v in range(15) if v not in f]
        assert len(nonincident) == 276 and min(nonincident) >= 0
        on = [sorted(f+[v]) for f in F for v in range(15) if v not in f
              and det(P, f+[v]) == 0]
        assert on == ([[11, 12, 13, 14]]*2 if flat else [])
        if not flat:
            assert min(nonincident) == 6
        # Positive projected areas and the claimed outer triangle.
        assert sum(plane(P, f)[0][2] for f in F) == 900
        assert min(plane(P, f)[0][2] for f in F) > 0
        print("template", flat, "supports", len(nonincident), "zeros", len(on),
              "smallest strict margin", min(z for z in nonincident if z))


def four_colors(F, n):
    nb = [set() for _ in range(n)]
    for f in F:
        for v in f:
            nb[v].update(set(f)-{v})
    color = [-1]*n
    for j, v in enumerate(F[0]):
        color[v] = j

    def go():
        options = [(set(range(4))-{color[j] for j in nb[v]}, v)
                   for v in range(n) if color[v] < 0]
        if not options:
            return True
        choices, v = min(options, key=lambda e: (len(e[0]), -len(nb[e[1]]), e[1]))
        for c in sorted(choices):
            color[v] = c
            if go():
                return True
        color[v] = -1
        return False

    assert go()
    return color


def source(which):
    if which == "hard":
        q = json.loads((HERE.parent/"hard-instance"/"polytope.json").read_text())
        P, F = q["vertices"], q["facets"]
    else:
        if which == "tetra":
            P = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
        elif which == "ico":
            P = run_path(str(HERE.parent/"transversals"/"search"/"verify.py"))["POINTS"]
        elif which == "poles":
            P = [(x, x*x, 0) for x in range(21)] + [(10, 145, 48), (10, 145, -48)]
        else:
            raise ValueError(which)
        F = []
        for f in combinations(range(len(P)), 3):
            d = [det(P, f+(i,)) for i in range(len(P)) if i not in f]
            if min(d) > 0 or max(d) < 0:
                F.append(f)
    oriented = []
    for f in sorted(tuple(sorted(t)) for t in F):
        d = [det(P, f+(i,)) for i in range(len(P)) if i not in f]
        assert min(d) > 0 or max(d) < 0
        oriented.append(f if max(d) < 0 else f[::-1])
    assert len(oriented) == 2*len(P)-4
    return P, oriented, four_colors(oriented, len(P))


def shared(W):
    # Solve for the two normal displacements, keeping one coordinate zero.
    (u, a), (v, b) = W
    i, j = max(combinations(range(3), 2),
               key=lambda t: abs(u[t[0]]*v[t[1]]-u[t[1]]*v[t[0]]))
    d = u[i]*v[j]-u[j]*v[i]
    assert d
    result = [0, 0, 0]
    result[i] = round(Fraction(a*v[j]-b*u[j], d))
    result[j] = round(Fraction(b*u[i]-a*v[i], d))
    return result


def build(which, fac, stride):
    P, F, col = source(which)
    G = from_facets(F, col)
    n = len(P)
    # The integer lift is checked by signs, with no use of numerical tolerances.
    scale = 30*10**fac
    height = 10000
    X = [[a*scale for a in p] for p in P]
    eq = defaultdict(list)
    split = {}
    labels = []
    boundary = []
    for i, f in enumerate(F):
        x, y = set(f) & set(F[G[i][2]])
        p, = set(f)-{x, y}
        j = f.index(p)
        p, x, y = f[j:]+f[:j]
        w, _ = plane(P, f)
        assert edge(x, y) == tuple(sorted(set(f) & set(F[G[i][2]])))
        pivot = max(range(3), key=lambda k: abs(w[k]))
        for q, h in ((x, 5), (y, 4)):
            key = edge(p, q)
            if key not in split:
                split[key] = len(X)
                X.append([(a+b)*(scale//2) for a, b in zip(P[p], P[q])])
            eq[key].append((w, h*height*abs(w[pivot])))
        v = [p, split[edge(p, x)], x, y, split[edge(p, y)]]
        for k, (a, b, h) in enumerate(PAT["points"][5:], 5):
            if k == 14 and stride and not i % stride:
                h += 1
            z = [(scale//30)*((30-a-b)*d+a*r+b*s) for d, r, s in zip(P[p], P[x], P[y])]
            z[pivot] += h*height*(1 if w[pivot] > 0 else -1)
            v.append(len(X))
            X.append(z)
        labels.append(v)
        boundary.extend([[v[j] for j in t] for t in PAT["faces"]])
    for e, demands in eq.items():
        i = split[e]
        X[i] = [a+b for a, b in zip(X[i], shared(demands))]
    assert len(X) == 23*n-44 and len(boundary) == 2*len(X)-4
    return X, boundary, F, G, labels

def expanded(F, G, labels, p):
    n = len(F)
    S = {v for v, f in enumerate(F) if p in f}
    answer = cycle(G, S)
    contacts = pairs(G, S, answer)
    D = [f for f in PAT["faces"] if 0 not in f]
    order = []
    for a in answer:
        if a >= n:
            order.append(sorted([p, *F[a-n]]))
            continue
        v = labels[a]
        A = set(F[a]) & set(F[G[a][0]])
        left = 0 if v[2] in A else 1
        f = (0, 2, 1) if left == 0 else (2, 0, 1)
        u, w = (f[t] for t in contacts[a])
        key = ''.join(map(str, edge(u, w)))
        row = PAT["paths"][key]
        for i in (row if u < w else row[::-1]):
            order.append(sorted([v[0], *(v[j] for j in D[i])]))
    assert len(order) == 21*n-len(S)
    assert all(len(set(t)&set(u)) == 3 for t, u in zip(order, order[1:]+order[:1]))
    return order


def supports(P, triangles, labels, stride):
    grouped = Counter()
    for f in triangles:
        (a, b, c), d = plane(P, f)
        at = []
        for i, (x, y, z) in enumerate(P):
            value = a*x+b*y+c*z-d
            assert value <= 0, (f, i, value)
            if not value:
                at.append(i)
        assert len(at) in (3, 4)
        grouped[tuple(at)] += 1
    quadr = {f for f in grouped if len(f) == 4}
    assert quadr == {tuple(t[11:15]) for i, t in enumerate(labels) if stride and not i % stride}
    assert all(k == len(f)-2 for f, k in grouped.items())
    return len(quadr)


def validate(P, faces, order, coarse):
    incidence = defaultdict(list)
    n = len(P)
    assert len(set(map(tuple, P))) == n
    assert len(order) == len(set(map(tuple, order)))
    assert set().union(*map(set, order)) == set(range(n))
    wall = {tuple(sorted(f)) for f in faces}
    assert len(wall) == 2*n-4
    volume, deep = 0, 0
    for t, u in zip(order, order[1:]+order[:1]):
        assert len(set(t)) == 4 and t == sorted(t)
        assert len(set(t)&set(u)) == 3
        d = det(P, t)
        assert d
        volume += abs(d)
        h = 4
        for i in range(4):
            f = tuple(t[:i]+t[i+1:])
            incidence[f].append((-1)**i*d)
            h -= f in wall
        assert (h == 4) == (max(t) < coarse)
        deep += h == 4
    assert {f for f, s in incidence.items() if len(s) == 1} == wall
    assert all(len(s) == 1 or len(s) == 2 and s[0]*s[1] < 0 for s in incidence.values())
    assert volume == sum(abs(det(P, [0, *f])) for f in faces)
    return deep


def main(which, stride, fac, apex, out):
    X, boundary, F, G, labels = build(which, fac, stride)
    n = len(F)//2+2
    quadr = supports(X, boundary, labels, stride)
    hist = Counter()
    print(which, n, len(X), len(boundary), "quadrilaterals", quadr, flush=True)
    for z in (range(n) if apex is None else [apex]):
        tets = expanded(F, G, labels, z)
        deep = validate(X, boundary, tets, n)
        hist[len(tets), deep] += 1
        if out:
            assert apex is not None
            obj = dict(core=which, n=n, apex=apex, scale=fac, stride=stride,
                       points=X, boundary=boundary, cycle=tets)
            Path(out).write_text(json.dumps(obj, separators=(',', ':'))+'\n')
    print("cycles by (length, interior cells):", sorted(hist.items()), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("name", choices=["tetra", "poles", "ico", "hard", "template"])
    parser.add_argument("--stride", type=int, default=0)
    parser.add_argument("--fac", type=int, default=25)
    parser.add_argument("--apex", type=int)
    parser.add_argument("--out")
    args = parser.parse_args()
    if args.name == "template":
        check_patch()
    else:
        main(args.name, args.stride, args.fac, args.apex, args.out)
