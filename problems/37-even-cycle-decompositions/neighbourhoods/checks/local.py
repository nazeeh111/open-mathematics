"""Small boundary profiles and an edge-connected signed test with a vertex cut."""
from itertools import product
from collections import Counter
from functools import cache


def need(condition):
    if not condition:
        raise ValueError("test failed")


def profiles():
    # Entries are fixed zeros, other zeros and ones at an outside vertex.
    cells = [c for c in product(range(5), repeat=3) if 1 <= sum(c) <= 4]

    def multisets(start, fixed, extra):
        if fixed == extra == 0:
            yield ()
            return
        for i in range(start, len(cells)):
            a,b,c = cells[i]
            if a <= fixed and b+c <= extra:
                for rest in multisets(i, fixed-a, extra-b-c):
                    yield ((a,b,c),) + rest

    totals = Counter()
    for q,boundary in product((5,6),(8,10)):
        for row in multisets(0, q, boundary-q):
            totals[q,boundary] += 1
            gains = sum(min(f+z,w) for f,z,w in row)
            if gains > boundary-6:
                need(q == 5 and all(z == 0 and w <= f for f,z,w in row))
                totals[q,boundary,"gain"] += 1
    limits = {(5,8):(414,9),(5,10):(3030,3),(6,8):(191,0),(6,10):(1830,0)}
    for (q,b), expected in limits.items():
        need((totals[q,b], totals[q,b,"gain"]) == expected)
    print("Profiles and positive gains", sum(a for a,_ in limits.values()),
          sum(b for _,b in limits.values()))


def signed():
    # Vertex labels 0..6, 7..13, then two common vertices 14,15.
    n = 16
    neighbours = [set() for _ in range(n)]
    marked = {frozenset((0,3)), frozenset((7,10))}

    def add(u,v):
        need(u != v and v not in neighbours[u])
        neighbours[u].add(v)
        neighbours[v].add(u)
    for k in (0,7):
        for i in range(4):
            for j in range(3):
                add(k+3+i,k+j)
            add(k+3+i,14+i//2)
    vertices = set(range(n))
    left = {0,1,2,7,8,9,14,15}
    need(all(len(row) == 4 and all((u in left) != (v in left) for v in row)
             for u,row in enumerate(neighbours)))
    need(all(not neighbours[i].intersection(range(7,14)) for i in range(7)))

    def weight(mask):
        inside = {i for i in vertices if mask >> i & 1}
        outside = vertices-inside
        edges = [(u,v) for u in inside for v in neighbours[u] if v in outside]
        b = len(edges)
        need(b >= 4)
        if len(inside)<4 or len(outside)<2 or b>10:
            return 0
        # Find the switch by exploring a spanning tree within the shore.
        s = next(iter(inside))
        pot = {s:0}
        stack = [s]
        switchable = True
        while stack:
            u = stack.pop()
            for v in neighbours[u] & inside:
                bit = pot[u] ^ (frozenset((u,v)) in marked)
                if v not in pot:
                    pot[v] = bit
                    stack.append(v)
                elif bit != pot[v]:
                    switchable = False
        if len(pot) != len(inside):
            return 0
        at = Counter(v for _,v in edges)
        base = 2 if b==4 else int(b==6 and len(outside)>=4 and sorted(at.values())==[2,2,2])
        if not switchable:
            return base
        ones = Counter(v for u,v in edges if pot[u] ^ (frozenset((u,v)) in marked))
        return max(base,6-b+sum(min(at[i]-ones[i],ones[i]) for i in at))

    full = (1<<n)-1
    values = {m:w for m in range(1,full) if (w:=weight(m))}

    @cache
    def opt(remaining):
        return max([0]+[w+opt(remaining^m) for m,w in values.items() if remaining&m == m])

    need(opt(full)==4)
    # First layer. The complement is bipartite with no marked edges.
    cycle = [14,3,0,5,15,12,7,10]
    used = {frozenset((u,v)) for u,v in zip(cycle, cycle[1:]+cycle[:1])
            if v in neighbours[u]}
    need(len(used)==len(set(cycle))==len(cycle) and marked <= used)
    need((len(used)-len(marked))%2 == 0)
    print("Nonempty proper shores", full-1, "maximum signed packing", opt(full))


if __name__ == "__main__":
    profiles()
    signed()
