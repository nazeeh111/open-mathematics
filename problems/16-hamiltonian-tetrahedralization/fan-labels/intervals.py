"""The linear size block formula and a witness constructor for a given cycle.

CLI input is a JSON object with triangles, turn, and open edges.
The geometry used to certify the open edges is supplied by the caller.
"""
from collections import defaultdict, Counter
from itertools import combinations
import json
import sys


def edge(a, b):
    return tuple(sorted((a, b)))


def sides(t):
    return tuple(combinations(sorted(t), 2))


class Formula:
    def __init__(self, triangles, turn, opened):
        self.T = {i: tuple(sorted(t)) for i, t in triangles.items()}
        self.turn = x, y, z = tuple(turn)
        self.opened = set(opened)
        self.index = {t: i for i, t in self.T.items()}
        assert len(self.index) == len(self.T)
        self.root = root = self.index[tuple(sorted(turn))]
        self.clauses = []
        self.num = 0
        self.aux = []
        self.block, self.gap = {}, {}
        self.ports = defaultdict(list)
        marked, crossed, skipped = defaultdict(list), defaultdict(list), defaultdict(list)
        link = defaultdict(lambda: defaultdict(list))
        for i, t in self.T.items():
            assert len(t) == len(set(t)) == 3
            for e in sides(t):
                self.ports[e].append(i)
            for v in t:
                a, b = set(t)-{v}
                link[v][a].append(b)
                link[v][b].append(a)
        assert len(self.T) == 2*len(link)-4
        assert all(len(p) == 2 for p in self.ports.values())
        assert self.opened <= self.ports.keys()
        assert not self.opened.intersection(sides(turn))
        for v, adj in link.items():
            ns = [next(iter(adj))]
            while len(ns) < len(adj):
                a, b = adj[ns[-1]]
                ns.append(b if len(ns) > 1 and a == ns[-2] else a)
            assert len(set(ns)) == len(ns) and ns[-1] in adj[ns[0]]
            if v in (x, y):
                continue
            options = []
            d = len(ns)
            rot = [self.index[tuple(sorted((v, ns[i-1], ns[i])))] for i in range(d)]
            for start in range(d):
                for width in range(1, min(4, d)):
                    spokes = frozenset(ns[(start+j) % d] for j in range(width))
                    if v == z and spokes != {x}:
                        continue
                    var = self.new()
                    self.block[v, spokes] = var
                    options.append(var)
                    marked[rot[start]].append(var)
                    marked[rot[(start+width) % d]].append(var)
                    for w in spokes:
                        crossed[edge(v, w)].append(var)
                    for j in range(1, width):
                        skipped[rot[(start+j) % d]].append(var)
            self.one(options)
        for t in self.T:
            self.one(marked[t])
        for options in crossed.values():
            for a, b in combinations(options, 2):
                self.clauses.append((-a, -b))
        for t in self.T:
            g = self.gap[t] = self.new()
            self.clauses.append((-g, *skipped[t]))
            self.clauses.extend((-a, g) for a in skipped[t])
        for i, t in self.T.items():
            hosts = [j for e in sides(t) if e in self.opened
                     for j in self.ports[e] if j not in (root, i)]
            self.clauses.append((-self.gap[i], *(-self.gap[j] for j in hosts)))

    def new(self):
        self.num += 1
        return self.num

    def one(self, options):
        if not options:
            self.clauses.append(())
            return
        s = options[0]
        for v in options[1:]:
            w = self.new()
            self.aux.append((w, s, v))
            self.clauses.extend([(-s,-v), (-s,w), (-v,w), (-w,s,v)])
            s = w
        self.clauses.append((s,))

    def dimacs(self, out):
        for i, g in self.gap.items():
            print("c gap", i, g, file=out)
        for (v, ns), b in self.block.items():
            print("c block", b, v, *sorted(ns), file=out)
        print("p cnf", self.num, len(self.clauses), file=out)
        for clause in self.clauses:
            print(*clause, 0, file=out)

    def witness(self, cycle):
        """Construct a block representation from a feasible cycle and check every clause."""
        assert len(cycle) == len(set(cycle)) and cycle[0] == self.root
        x, y, z = self.turn
        missing = set(self.T) - set(cycle)
        mixed = set()
        for i, j in zip(cycle, cycle[1:]+cycle[:1]):
            e = tuple(sorted(set(self.T[i]) & set(self.T[j])))
            assert len(e) == 2 and e not in mixed
            mixed.add(e)
        assert set(sides((x,y,z))) & mixed == {edge(x,y), edge(y,z)}
        adj = defaultdict(set)
        for a, b in self.ports:
            adj[a].add(b)
            adj[b].add(a)
        color = {x: 0}
        todo = [x]
        for a in todo:
            for b in adj[a]:
                blue = color[a] ^ int(edge(a,b) in mixed)
                if b not in color:
                    color[b] = blue
                    todo.append(b)
                assert color[b] == blue
        dist = {x: 0, y: 0}
        todo = [x, y]
        for a in todo:
            for b in adj[a]:
                if b not in dist and color[a] == color[b]:
                    dist[b] = dist[a]+1
                    todo.append(b)
        assert len(dist) == len(adj)
        assert missing == {i for i, t in self.T.items() if len(set(map(color.get, t))) == 1}
        plain = set(self.ports)-mixed
        chosen = {v: set() for v in adj}
        # Each component of omitted triangles is a triangulated disk.
        rest = set(missing)
        while rest:
            disk = [rest.pop()]
            for i in disk:
                for e in sides(self.T[i]):
                    for j in self.ports[e]:
                        if j in rest:
                            disk.append(j)
                            rest.remove(j)
            tri = [self.T[i] for i in disk]
            E = {e for t in tri for e in sides(t)}
            assert E <= plain
            plain -= E
            sites = {v for e in E for v in e}
            p = min(sites, key=dist.get)
            assert sum(dist[t] == dist[p] for t in sites) == 1
            base = edge(x, z) if edge(x, z) in E else min(e for e in E if p in e)
            b, = set(base)-{p}
            removed = []
            while tri:
                cnt = Counter(e for t in tri for e in sides(t))
                rim = {v for e, c in cnt.items() if c == 1 for v in e}
                chord = {v for e,c in cnt.items() if c > 1 and set(e) <= rim for v in e}
                v = min(rim - chord - set(base))
                removed.append(v)
                tri = [t for t in tri if v not in t]
            order = [p,b]+removed[::-1]
            rank = {v: j for j,v in enumerate(order)}
            assert set(rank) == sites
            for a,b in E:
                if rank[a] > rank[b]:
                    a,b = b,a
                chosen[b].add(a)
        for a,b in plain:
            if dist[a] > dist[b]:
                a,b = b,a
            assert dist[b] == dist[a]+1
            chosen[b].add(a)
        true = {self.gap[i] for i in missing}
        true.update(self.block[v, frozenset(ns)] for v,ns in chosen.items() if v not in (x,y))
        for w,s,t in self.aux:
            if s in true or t in true:
                true.add(w)
        for clause in self.clauses:
            assert any((abs(lit) in true) == (lit > 0) for lit in clause), clause
        return len(missing), sum(len(ns) == 3 for ns in chosen.values())


if __name__ == "__main__":
    data = json.load(sys.stdin)
    model = Formula(dict(enumerate(data["triangles"])), data["turn"],
                    {edge(*e) for e in data["open"]})
    model.dimacs(sys.stdout)
