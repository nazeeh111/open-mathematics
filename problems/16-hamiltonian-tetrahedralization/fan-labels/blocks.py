"""Compare orientation, corner, cycle and contraction counts without a solver."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import factorial
from pathlib import Path
import sys


def rotations(text):
    return [tuple(ord(x)-97 for x in word) for word in text.split(',')]


def edge(i, j):
    return (min(i, j), max(i, j))


def triangles(neighbors):
    T = {tuple(sorted((v, w, t))) for v, ns in enumerate(neighbors)
         for w, t in zip(ns, ns[1:]+ns[:1])}
    assert len(T) == 2*len(neighbors)-4
    return sorted(T)


def reachable(S, neighbors):
    reached = {min(S)}
    todo = list(reached)
    for v in todo:
        for w in neighbors[v]:
            if w in S and w not in reached:
                reached.add(w)
                todo.append(w)
    return reached == S


@lru_cache(None)
def beta(vertices, edges):
    """Absolute chromatic derivative at 1, by partitions into independent sets."""
    adj = defaultdict(set)
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    groups = []

    def visit(i):
        if i == len(vertices):
            j = len(groups)-2
            return (-1)**j * factorial(j)
        v = vertices[i]
        z = 0
        for block in groups:
            if not block & adj[v]:
                block.add(v)
                z += visit(i+1)
                block.remove(v)
        groups.append({v})
        z += visit(i+1)
        groups.pop()
        return z
    return abs(visit(0))


def rim_and_removable(group, base):
    side_count = Counter(e for t in group for e in combinations(t, 2))
    rim = {v for e, count in side_count.items() if count == 1 for v in e}
    blocked = {v for e, count in side_count.items() if count > 1 and set(e) <= rim
               for v in e}
    return rim, sorted(rim - blocked - set(base))


@lru_cache(None)
def canonical(group, base):
    """Inclusion-exclusion over legal sets of boundary sinks."""
    if not group:
        return 1
    rim, candidates = rim_and_removable(group, base)
    assert candidates
    result = 0
    for n in range(1, len(candidates)+1):
        for sinks in combinations(candidates, n):
            if any(len(set(t) & set(sinks)) > 1 for t in group):
                continue
            D = group
            for v in sinks:
                if v not in rim_and_removable(D, base)[1]:
                    break
                D = tuple(t for t in D if v not in t)
            else:
                result += (-1)**(n+1) * canonical(D, base)
    return result


def predicted(T, edges, neighbors, red, x, y, z):
    def quotient(collapse):
        V = tuple(sorted(set(map(collapse, range(len(neighbors))))))
        E = tuple(sorted({edge(collapse(a), collapse(b)) for a, b in edges
                          if collapse(a) != collapse(b)}))
        return beta(V, E)

    all_reduced = (quotient(lambda v: (x if v == z else v) if v in red else y) *
                   quotient(lambda v: x if v in red else v))
    omitted = {frozenset(t) for t in T if len(set(t)&red) != 1 and len(set(t)&red) != 2}
    number = 1
    missing_faces = 0
    special = True
    while omitted:
        group = [omitted.pop()]
        for t in group:
            extra = {q for q in omitted if len(q & t) == 2}
            group.extend(extra)
            omitted -= extra
        vs = set().union(*group)
        count = Counter(e for t in group for e in combinations(sorted(t), 2))
        rim = {v for e, c in count.items() if c == 1 for v in e}
        interior = vs-rim
        missing_faces += len(interior)
        source = x if vs <= red else y
        allowed = red if source == x else set(range(len(neighbors)))-red
        layer = {source}
        old = set()
        while not (layer & vs):
            old.update(layer)
            layer = {w for v in layer for w in neighbors[v] if w in allowed}-old
            assert layer
        p, = layer & vs
        base = x in vs and z in vs
        disk = tuple(sorted(tuple(sorted(t)) for t in group))
        first_edges = [edge(x,z)] if base else [e for e in count if p in e]
        ways = sum(canonical(disk, e) for e in first_edges)
        number *= ways
        if not interior:
            assert ways == (1 if base else sum(p in e for e in count))
        elif len(interior) == 1 and all(interior <= t for t in group):
            assert ways == (len(rim)-2 if base else 3*len(rim)-5)
        else:
            special = False
    return all_reduced, missing_faces, number, special


def orientation_counts(T, edges, neighbors, x, y, z, totals):
    V = set(range(len(neighbors)))
    off = sorted(V-{x,y,z})
    fixed = set()
    free = []
    for e in edges:
        a, b = e
        if x in e:
            fixed.add((x, a+b-x))
        elif y in e:
            fixed.add((a+b-y, y))
        elif z in e:
            fixed.add((z, a+b-z))
        else:
            free.append(e)
    all_reduced, tight = Counter(), Counter()
    gaps = {}
    for bits in product((0,1), repeat=len(free)):
        arrows = fixed | {e[::-1] if b else e for b, e in zip(bits, free)}
        pred = {v: {a for a, b in arrows if b == v} for v in V}
        succ = {v: {b for a, b in arrows if a == v} for v in V}
        if any(not pred[v] for v in V-{x}) or any(not succ[v] for v in V-{y}):
            continue
        order = []
        rest = set(V)
        while rest:
            v = next((v for v in rest if not rest & pred[v]), None)
            if v is None:
                break
            order.append(v)
            rest.remove(v)
        if rest:
            continue
        totals["orientations"] += 1
        rank = {v: j for j, v in enumerate(order)}
        rec = {t: sorted(t, key=rank.get)[1] for t in T}
        assert Counter(rec.values()) == Counter({v: 2 for v in V-{x,y}})
        for bits in product((0, 1), repeat=len(off)):
            red = frozenset({x,z}|{v for v, b in zip(off, bits) if b})
            totals["block_choices"] += 1
            blocks = {v: (pred[v] if v in red else succ[v]).copy() for v in V}
            doubles = {e for e in edges if e[0] in blocks[e[1]] and e[1] in blocks[e[0]]}
            private = all(any(v not in blocks[u] for u in blocks[v]) for v in V-{x,y})
            if private:
                totals["private"] += 1
            if not doubles:
                assert private
                all_reduced[red] += 1
                need = sum(max(0, len(blocks[v])-2) for v in V)
                if red not in gaps or need < gaps[red]:
                    gaps[red], tight[red] = need, 1
                elif need == gaps[red]:
                    tight[red] += 1
            # Direct deletion using the two triangle recipients, without ranks.
            owners = rec.copy()
            left = set(doubles)
            while True:
                available = []
                for a, b in sorted(left):
                    ts = [t for t in T if a in t and b in t]
                    i, j = ts
                    if {owners[i], owners[j]} == {a,b}:
                        available.append((a,b,i,j))
                if not available:
                    break
                a,b,i,j = available[-1]
                blocks[a].remove(b)
                blocks[b].remove(a)
                owners[i], owners[j] = owners[j], owners[i]
                left.remove((a, b))
            assert bool(left) == (not private)
            if private:
                assert all(blocks[v] for v in V-{x,y})
                for t in T:
                    marks = [v for v in t if sum(w in blocks[v] for w in t) == 1]
                    assert marks == [owners[t]]
                    gaps_at = sum(sum(w in blocks[v] for w in t) == 2 for v in t)
                    assert gaps_at == int(len(set(t)&red) in (0, 3))
    return all_reduced, gaps, tight


def check(neighbors, totals):
    T = triangles(neighbors)
    E = sorted({e for t in T for e in combinations(t, 2)})
    V = set(range(len(neighbors)))
    totals["graphs"] += 1
    for F in T:
        for y in F:
            x, z = sorted(set(F)-{y})
            totals["roots"] += 1
            reduced, excess, tight = orientation_counts(T, E, neighbors, x, y, z, totals)
            off = sorted(V-set(F))
            for bits in product((0,1), repeat=len(off)):
                red = frozenset({x,z}|{v for v,b in zip(off,bits) if b})
                if not (reachable(red, neighbors) and reachable(V-red, neighbors)):
                    assert reduced[red] == 0
                    continue
                totals["cycles"] += 1
                num, w, best, special = predicted(T, E, neighbors, red, x, y, z)
                assert num == reduced[red] > 0
                totals["reduced"] += num
                if special:
                    totals["polygon_or_wheel"] += 1
                    if w:
                        totals["with_wheel"] += 1
                assert (excess[red], tight[red]) == (w, best), (
                    F, y, red, excess[red], tight[red], w, best)
                totals["minimum"] += best


def main(cap):
    totals = Counter()
    for line in Path(__file__).with_name("simple.txt").read_text().splitlines():
        size, text = line.split()
        if int(size) <= cap:
            check(rotations(text), totals)
    print(dict(sorted(totals.items())))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 7)
