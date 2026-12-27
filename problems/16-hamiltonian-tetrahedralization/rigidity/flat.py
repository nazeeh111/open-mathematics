"""Produce rational realizations with prescribed plane sections.

The sphere has two caps over the octagons of an antiprism. These are
checks of attainability. The general proof is independent of the search.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json
from math import lcm
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("enable assertions")

V = set(range(18))
T = [tuple(sorted((i, (i+1) % 16, (i+2) % 16))) for i in range(16)]
T += [tuple(sorted((i, (i+2) % 16, 16+i % 2))) for i in range(16)]
G = {v: set().union(*(f for f in T if v in f)) - {v} for v in V}
EDGES = {(v, w) for v in V for w in G[v] if v < w}


def orbit(mark):
    def image(i, r, s):
        return (r+s*i) % 16 if i < 16 else 16+(i+r) % 2
    return {tuple(sorted(image(i, r, s) for i in mark))
            for r in range(16) for s in (-1, 1)}


def polygon(x):
    link = {v: G[v] & G[x] for v in G[x]}
    assert all(len(s) == 2 for s in link.values())
    a = min(link)
    rim = [a, min(link[a])]
    while len(rim) < len(link):
        v, = link[rim[-1]] - {rim[-2]}
        assert v not in rim
        rim.append(v)
    assert a in link[rim[-1]]
    return rim


def connected(group):
    queue = [min(group)]
    seen = set(queue)
    for v in queue:
        step = (G[v] & group)-seen
        seen.update(step)
        queue.extend(step)
    return group == seen


def numbering(sites, rim, target):
    """An order from the own-sign rim to the other side."""
    @lru_cache(maxsize=None)
    def walk(left):
        if not left:
            return ()
        for v in sorted(left):
            if G[v] & (rim | (sites-left)) and G[v] & (target | left):
                rest = walk(left - {v})
                if rest is not None:
                    return (v,) + rest
        return None
    return walk(frozenset(sites))


def abscissae(x, section):
    R = polygon(x)
    free = V - section
    for size in range(1, len(free)//2+1):
        for part in combinations(sorted(free), size):
            neg = set(part)
            pos = free-neg
            if not all(G[v] & neg and G[v] & pos for v in section):
                continue
            if not connected(neg) or not connected(pos):
                continue
            sign = {v: int(v in pos)-int(v in neg) for v in V}
            if any(not sign[v] and sign[R[j-1]]*sign[R[(j+1) % len(R)]] != -1
                   for j, v in enumerate(R)):
                continue
            if sum(sign[v] != sign[R[j-1]] and sign[v] != 0 for j, v in enumerate(R)) != 2:
                continue
            X = {v: Q(0) for v in section if v != x}
            Y = {v: Q(sign[R[j-1]]) for j, v in enumerate(R) if not sign[v]}
            for s, side in [(1, pos), (-1, neg)]:
                first, = [j for j, v in enumerate(R) if sign[v] == s and sign[R[j-1]] != s]
                arc = [v for v in R[first:]+R[:first] if sign[v] == s]
                for j, v in enumerate(arc):
                    t = Q(2*j+1-len(arc), 2*len(arc)+2)
                    X[v], Y[v] = s*(1-t*t)/(1+t*t), 2*s*t/(1+t*t)
                order = numbering(side-set(R), set(arc), V-side-{x})
                if order is None:
                    break
                for j, v in enumerate(order):
                    X[v] = s*Q(len(order)-j, 2*len(order)+2)
            else:
                return X, Y
    raise AssertionError(("no section", x, section))


def solve(X, Y):
    W = set(X)
    flow = defaultdict(int)
    for a, b in sorted(EDGES):
        if a not in W or b not in W or X[a] == X[b]:
            continue
        if X[a] > X[b]:
            a, b = b, a
        flow[a, b] += 1
        while a not in Y:
            u = min(i for i in G[a] & W if X[i] < X[a])
            flow[u, a] += 1
            a = u
        while b not in Y:
            v = min(i for i in G[b] & W if X[b] < X[i])
            flow[b, v] += 1
            b = v
    weight = {}
    for i in W:
        for j in G[i] & W:
            val = Q(1) if X[j] == X[i] else (flow[i, j]-flow[j, i])/(X[j]-X[i])
            assert val > 0
            weight[i, j] = val

    active = sorted(W - Y.keys())
    rows = []
    for i in active:
        total = sum(weight[i, j] for j in G[i] & W)
        rows.append([total if j == i else -weight.get((i, j), Q(0)) for j in active] +
                    [sum((Y[j]*weight[i, j] for j in Y if j in G[i]), Q(0))])
    for i in range(len(rows)):
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for j in range(len(rows)):
            if i != j and rows[j][i]:
                rows[j] = [v-rows[j][i]*u for u, v in zip(rows[i], rows[j])]
    for i, v in enumerate(active):
        Y[v] = rows[i][-1]
    for i in active:
        for F in (X, Y):
            assert sum((F[j]-F[i])*weight[i, j] for j in G[i] & W) == 0
    return weight


def lift(x, X, Y, weight):
    faces = [f for f in T if x not in f]
    adj = defaultdict(list)
    for f in faces:
        for e in combinations(f, 2):
            adj[e].append(f)
    affine = {faces[0]: (Q(0), Q(0), Q(0))}
    queue = [faces[0]]
    for f in queue:
        for i, j in combinations(f, 2):
            a, b, c = Y[i]-Y[j], X[j]-X[i], X[i]*Y[j]-X[j]*Y[i]
            k, = set(f) - {i, j}
            test = a*X[k]+b*Y[k]+c
            assert test
            d = weight[i, j]*(1 if test > 0 else -1)
            for g in adj[i, j]:
                if f == g:
                    continue
                ell = tuple(u-w*d for u, w in zip(affine[f], (a, b, c)))
                if g in affine:
                    assert ell == affine[g]
                else:
                    queue.append(g)
                    affine[g] = ell
    assert len(affine) == len(faces)
    h = {}
    for t, (a, b, c) in affine.items():
        for i in t:
            v = a*X[i]+b*Y[i]+c
            assert h.setdefault(i, v) == v
    shift = 1-min(h.values())
    points = []
    for i in sorted(V):
        if i == x:
            points.append([0, 0, 0, 1])
            continue
        row = (X[i], Y[i], Q(1), h[i]+shift)
        den = lcm(*(a.denominator for a in row))
        points.append([int(a*den) for a in row])
    return points


def examples():
    for size in (4, 5):
        for case in combinations(sorted(V), size):
            A = set(case)
            degree = max(len(A & G[v]) for v in A)
            if (size == 5 and degree) or degree >= 3 or any(set(t) <= A for t in T):
                continue
            if case != min(orbit(case)):
                continue
            x = min(v for v in A if len(A & G[v]) == degree)
            X, Y = abscissae(x, A)
            yield dict(section=case, origin=x, rows=lift(x, X, Y, solve(X, Y)))


def main():
    records = list(examples())
    data = json.dumps(records, separators=(",", ":"))+"\n"
    target = Path(__file__).with_name("sections.json")
    if sys.argv[1:] == ["--write"]:
        target.write_text(data)
    else:
        assert not sys.argv[1:]
        assert data == target.read_text()
    print("sections up to symmetry", len(records), "bytes", len(data))


if __name__ == "__main__":
    main()
