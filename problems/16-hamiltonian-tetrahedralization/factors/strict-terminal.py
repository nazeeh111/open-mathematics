"""Check the local Hamiltonian profiles used in strict-terminal.md."""
from itertools import permutations
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
solver = run_path(str(ROOT / "degree4/deletion84.py"))["local_path"]
generator = run_path(str(ROOT / "hard-instance/generate.py"))
_, rotation = generator["mckay_sphere"]()  # authenticates the planar-code file
deleted = 11
vertices = [i for i in range(38) if i != deleted]
rows = tuple(tuple(vertices.index(w - 1) for w in rotation[v] if w - 1 != deleted)
             for v in vertices)
ports = tuple(vertices.index(w - 1) for w in rotation[deleted])

# A covering path between two ports would close to a Hamiltonian cycle
# through deleted in the source graph. The jumps below force a directed
# transition in a Hamiltonian path. Removing it splits the path as prescribed.
assert not any(solver(rows, a, b) for a, b in permutations(ports, 2))
singles = {vertices[a] for a in ports if solver(rows, a, None)}
terminal = set()
for c in ports:
    a, b = [x for x in ports if x != c]
    if solver(rows, a, None, ((b, c),)):
        terminal.add(vertices[c])
assert singles == {6, 10, 15} and terminal == {15}

# In the two-copy graph every spanning path uses one seam edge. Test
# possible ends in one copy by allowing every one of its three entry ports.
ends = {v for v in vertices if any(
    solver(rows, a, vertices.index(v)) for a in ports if vertices[a] != v)}
assert ends == set(vertices) - singles
c = vertices.index(5)
contacts = {vertices[k]: sorted(vertices[a] for a in ports
                                if solver(rows, c, a, ((c, k),)))
            for k in rows[c]}
assert contacts == {1: [], 10: [6], 6: [10]}
assert {vertices[k] for k in rows[c]} & ends == {1}
print("single visits", sorted(singles), "split terminal ports", sorted(terminal))
print("74-node capped graph: 68 endpoints; puncture 5 gives strict 73-node patch")
print("entry port -> inner seam ports", contacts)

# Deleting further nodes in F can be checked by enumerating distinct seam
# crossings between its left and right halves. Require the order and
# orientation of each jump so independent local paths concatenate.
from collections import Counter


def entry_ports(removed):
    halves = [set(vertices) - {5}, set(vertices)]
    for label in removed:
        half, v = divmod(label, 38)
        halves[half].remove(v)
    lists = [sorted(h) for h in halves]
    graphs = [tuple(tuple(vs.index(w - 1) for w in rotation[v] if w - 1 in vs)
                    for v in vs) for vs in lists]
    seam = sorted(singles.intersection(*halves))

    def span(entry, crossings):
        for half, vs in enumerate(lists):
            visits = [(entry if j == 0 else crossings[j - 1],
                       None if j == len(crossings) else crossings[j])
                      for j in range(half, len(crossings) + 1, 2)]
            used = set()
            for a, b in visits:
                names = {a} if b is None else {a, b}
                if names & used:
                    return False
                used.update(names)
            start = vs.index(visits[0][0])
            stop = visits[-1][1]
            jumps = tuple((vs.index(prev[1]), vs.index(nxt[0]))
                          for prev, nxt in zip(visits, visits[1:]))
            route = solver(graphs[half], start, None if stop is None else vs.index(stop), jumps)
            if not route:
                return False
            assert all(route.index(b) == route.index(a) + 1 for a, b in jumps)
        return True

    orders = [order for n in range(1, len(seam) + 1) for order in permutations(seam, n)]
    return tuple(k for k in sorted(contacts)
                 if k in halves[0] and any(span(k, order) for order in orders))


nodes = [v for v in vertices if v != 5] + [38 + v for v in vertices]
profiles = {d: entry_ports([d]) for d in nodes}
assert Counter(profiles.values()) == {
    (): 12, (6,): 5, (10,): 3, (6, 10): 30, (1, 10): 6, (1, 6, 10): 17}
triangles, _ = generator["mckay_sphere"]()
apex = 15
assert apex not in triangles[deleted] and apex not in triangles[5]
star = [d for d in vertices if apex in triangles[d]]
assert star == [24, 28, 29, 34]
assert all({6, 10} <= set(profiles[d]) for d in star)
assert {6, 10} <= set(entry_ports(star))
print("single-deletion entry profiles", sorted(Counter(profiles.values()).items()))
print("private apex", apex, "star", star, "survives at ports 6 and 10")
