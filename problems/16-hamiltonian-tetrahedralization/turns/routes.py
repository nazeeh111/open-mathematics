"""Exhaustive path covers for small disks. Standard library, Python 3.10+."""

import json
from collections import Counter
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use an interpreter with assertions enabled.")

HERE = Path(__file__).resolve().parent
SIX = range(6)


def ring(i):
    return {i, (i+1) % 6}


def fixture(chords):
    """One even disk for each of the 18 possible sets of chords."""
    if not chords:
        return json.loads((HERE.parent / "hexagon/h1q.json").read_text())["disk"]
    rim = [i for i in SIX if (i-1) % 6 not in chords]
    outer = [[i, (i+1) % 6, (i+2) % 6] for i in sorted(chords)]
    if len(rim) == 3:
        return outer + [rim]
    if len(rim) == 5:
        # A hexagonal suspension minus three consecutive faces at one pole.
        j = (rim.index(min(chords))-2) % 5
        x, a, b, c, d = rim[j:]+rim[:j]
        eq = [a, b, c, d, 6, 7, a]
        return outer+[[p, eq[i], eq[i+1]] for i in SIX
                      for p in ([8] if i < 3 else [x, 8])]
    assert len(rim) == 4
    if (min(chords)+3) % 6 in chords:
        return outer+[[a,b,6] for a,b in zip(rim, rim[1:]+rim[:1])]
    # Octahedron minus the two triangles on one edge.
    j, = [j for j in range(4) if rim[j] in chords and rim[(j+1) % 4] in chords]
    a, x, b, y = rim[j:]+rim[:j]
    return outer+[[p,q,r] for p in [a,6] for q in [b,7] for r in [x,y]
                  if (p,q) != (a,b)]


def inspect(disk):
    """Check the boundary, vertex links, Euler characteristic and even degrees."""
    edges = Counter(frozenset(s) for t in disk for s in combinations(t, 2))
    assert set(edges.values()) == {1,2}
    assert {s for s in edges if edges[s] == 1} == {frozenset(ring(i)) for i in SIX}
    sites = set().union(*disk)
    assert len(sites)-len(edges)+len(disk) == 1
    assert len(set(map(frozenset,disk))) == len(disk)
    for u in sites:
        link = [set(t)-{u} for t in disk if u in t]
        deg = Counter(v for s in link for v in s)
        assert len(deg) % 2 == 0
        assert sorted(deg.values()) == ([1,1]+[2]*(len(deg)-2)
                                        if u in SIX else [2]*len(deg))
        reach = {min(deg)}
        for _ in link:
            for s in link:
                if s & reach:
                    reach |= s
        assert reach == deg.keys()
    return {i for i in SIX if frozenset((i,(i+2) % 6)) in edges}


def coverings(disk, off):
    """Delete exactly one side per triangle. Discard closed components."""
    tri = [set(t) for t in disk]
    adj = [{j for j,v in enumerate(tri) if len(u & v) == 2} for u in tri]
    owner = [next(j for j,t in enumerate(tri) if ring(i) <= t) for i in SIX]
    free = set(range(len(tri)))
    for i in off:
        if owner[i] not in free:
            return
        free.remove(owner[i])

    def trace():
        seen = set()
        paths = []
        for i,t in enumerate(owner):
            if i in off or t in seen:
                continue
            walk = []
            last = None
            while True:
                assert t not in seen
                seen.add(t)
                walk.append(t)
                steps = adj[t]-{last}
                if not steps:
                    break
                last, (t,) = t, steps
            j, = [j for j in SIX if j != i and j not in off and owner[j] == t]
            paths.append(([i,j],walk))
        if len(seen) == len(disk):
            assert len(paths) == 2
            yield paths

    def match(nodes):
        if not nodes:
            yield from trace()
            return
        a = min(nodes,key=lambda i:(len(adj[i] & nodes),i))
        for b in sorted(adj[a] & nodes):
            adj[a].remove(b)
            adj[b].remove(a)
            yield from match(nodes-{a,b})
            adj[a].add(b)
            adj[b].add(a)

    yield from match(free)


def key(pairs):
    return frozenset(frozenset(p) for p in pairs)


def choose(disk, pairs):
    off = set(SIX)-set().union(*pairs)
    for paths in coverings(disk, off):
        if key(pairs) == key(e for e,_ in paths):
            return paths
    raise AssertionError((disk,pairs))


def tests():
    n = accepted = excluded = restored = 0
    for mask in range(64):
        chords = {i for i in SIX if mask >> i & 1}
        if any((i+1)%6 in chords for i in chords):
            continue
        n += 1
        disk = fixture(chords)
        assert inspect(disk) == chords
        for i,j in combinations(SIX,2):
            if (i-j) % 6 in (1,5):
                continue
            a,b,c,d = sorted(set(SIX)-{i,j})
            options = [key([[a,b],[c,d]]),key([[a,d],[b,c]])]
            both = key(ring(k) for k in chords if not ring(k) & {i,j})
            possible = {t for t in options if len(both) <= 1 and both <= t}
            obtained = {key(p for p,_ in walks) for walks in coverings(disk, {i,j})}
            assert obtained == possible
            accepted += len(obtained)
            excluded += 2-len(obtained)
        for i in SIX:
            j = (i+(4 if {i,(i+3)%6} <= chords else 3))%6
            choose(disk,[ring(i),ring(j)])
            restored += 1
    print(n,"chord sets,",accepted,"feasible,",excluded,"excluded,",restored,
          "successful ring substitutions")
    assert n == 18
    # A chordless slit in the suspension of an octagon. Sides 4 and 5
    # are left out. This adjacent omission cannot support the nested pairing.
    cycle = [4,6,7,0,1,8,9,3]
    disk = [[10,u,v] for u,v in zip(cycle,cycle[1:]+cycle[:1])]
    for u,h in [(5,cycle[:4]),(2,cycle[4:])]:
        disk += [[u,v,w] for v,w in zip(h,h[1:])]
    assert not inspect(disk)
    assert not list(coverings(disk,{4,5}))
    print("adjacent omission control passed")


if __name__ == "__main__":
    tests()
