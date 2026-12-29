"""Assemble charge traces from the ordinary rows. The Lean checker
independently verifies every positive conflict and every forced addition.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import sys

def read(path):
    with path.open(encoding="ascii") as f:
        for line in f:
            yield tuple(map(int, line.split()))

class Surface:
    """Rebuild both incident triangles and endpoints from the rotations."""
    def __init__(self, n, rotation):
        assert n >= 4 and len(rotation) == 3 * n
        rows = [rotation[p:p+3] for p in range(0, 3*n, 3)]
        successor = {}
        for u, row in enumerate(rows):
            assert len(set(row)) == 3 and u not in row
            for j, v in enumerate(row):
                assert 0 <= v < n and u in rows[v]
                successor[v,u] = u, row[(j+1) % 3]
        darts = [(u,v) for u,row in enumerate(rows) for v in row]
        site = {}
        degree = []
        for start in darts:
            if start in site:
                continue
            d = start
            ring = set()
            while d not in site:
                site[d] = len(degree)
                assert d[0] not in ring
                ring.add(d[0])
                d = successor[d]
            assert d == start and len(ring) >= 4
            degree.append(len(ring))
        assert 2 * len(degree) == n + 4
        self.fours = {v for v, d in enumerate(degree) if d == 4}
        self.faces = [frozenset(site[u,v] for v in row) for u,row in enumerate(rows)]
        assert len(set(self.faces)) == n and all(len(t) == 3 for t in self.faces)
        self.edges = []
        for u,v in darts:
            if u < v:
                x,y = sorted((site[u,v], site[v,u]))
                assert self.faces[u] & self.faces[v] == {x,y} and x < y
                self.edges.append((x,y,u,v))
        assert len(set(e[:2] for e in self.edges)) == 3*n//2
        faces = set(self.faces)
        for e,d in combinations(self.edges,2):
            sites = frozenset(e[:2] + d[:2])
            if len(sites) == 3:
                assert (sites in faces) == bool(set(e[2:]) & set(d[2:]))

    def opening(self, f):
        assert 0 <= f < len(self.faces)
        rim = self.faces[f]
        excluded = self.fours - rim
        ordinary = {i for i,(x,y,u,v) in enumerate(self.edges)
                    if f not in (u,v) and excluded.isdisjoint((x,y))}
        return rim, excluded, ordinary


def conflict(S, rim, pool):
    """Return a binary refutation tree or None for a feasible assignment."""
    placed = [[] for _ in range(2+len(S.faces)//2)]
    faces = set(S.faces)

    def accepts(x, y):
        L = placed[x]
        return x not in rim and (not L or
            (len(L) == 1 and frozenset((x,y,L[0])) in faces))

    def search(todo):
        if not todo:
            return None
        for i in todo:
            x,y = S.edges[i][:2]
            if not accepts(x,y) or not accepts(y,x):
                break
        else:
            i = todo[0]
            x,y = S.edges[i][:2]
        rest = [j for j in todo if j != i]
        branches = []
        for u,v in ((x,y),(y,x)):
            if not accepts(u,v):
                branches.append(())
                continue
            placed[u].append(v)
            result = search(rest)
            placed[u].pop()
            if result is None:
                return None
            branches.append(result)
        return i, *branches

    return search(sorted(pool))


def nodes(tree):
    if tree:
        i,l,r = tree
        yield i
        yield from nodes(l)
        yield from nodes(r)


def trace(S, f, rows):
    rim, _, ordinary = S.opening(f)
    assert rows and len(set(rows)) == len(rows)
    pool = set()
    partners = [set() for _ in S.edges]
    for a,b in rows:
        assert a <= b and {a,b} <= ordinary
        if a == b:
            pool.add(a)
        else:
            partners[a].add(b)
            partners[b].add(a)

    @lru_cache(None)
    def refutation(U):
        return conflict(S, rim, U)

    def trim(tree):
        # A refutation on a subset suffices. Omitting irrelevant sides
        # shrinks the two-way branches that Lean must reduce.
        U = set(nodes(tree))
        for i in sorted(U, reverse=True):
            if i in U:
                smaller = refutation(frozenset(U - {i}))
                if smaller:
                    tree = smaller
                    U = set(nodes(tree))
        return tree

    steps = []
    while not (last := refutation(frozenset(pool))):
        before = len(pool)
        for i in sorted(ordinary - pool):
            if partners[i] <= pool:
                continue
            trial = refutation(frozenset(pool | partners[i]))
            if trial:
                steps.append((i,trim(trial)))
                pool.add(i)
                if refutation(frozenset(pool)):
                    break
        if len(pool) == before:
            raise ValueError("No further charge inference")
    return steps, trim(last)


def expr(tree):
    if not tree:
        return ".stop"
    i,l,r = tree
    return f"(.pick {i} {expr(l)} {expr(r)})"


def literal(items, width, indent="    "):
    lines = [", ".join(items[i:i+width]) for i in range(0,len(items),width)]
    return "[\n" + indent + (",\n"+indent).join(lines) + "]"


def graph_name(label,n):
    return f"order{n}record{label}"


def graph_section(label,n,S):
    entries = [f"⟨{x},{y},{a},{b}⟩" for x,y,a,b in S.edges]
    return (f"def {graph_name(label,n)} : List Edge := " +
            literal(entries, 6, "  ") + "\n")


def opening_section(label,n,f,S,rows,counts):
    name = f"Order{n}Record{label}Opening{f}"
    rim, excluded, _ = S.opening(f)
    steps, last = trace(S, f, rows)
    counts["additions"] += len(steps)
    counts["selections"] += len(rows)
    counts["probes"] += sum(len(list(nodes(tree))) for _,tree in steps) + len(list(nodes(last)))
    records = literal([f"({a},{b})" for a,b in rows], 9)
    parts = [f"namespace {name}", "", "def board : Board where",
             f"  rim := {sorted(rim)}", f"  excluded := {sorted(excluded)}",
             f"  sides := {graph_name(label,n)}", "",
             f"def rows : Table := {records}", "", "def certificate : Trace :="]
    parts.extend(f"  .force {i} {expr(tree)} <|" for i,tree in steps)
    parts += [f"  .done {expr(last)}", "",
              "theorem checked : check board rows (seed rows) certificate = true := rfl",
              "",
              "theorem available (g : Realization) (law : Lawful board g) :",
              "    ∃ row, row ∈ rows ∧ Available board g row.1 ∧ Available board g row.2 :=",
              "  cover_sound certificate checked g law", "",
              "#print axioms available", "", f"end {name}", ""]
    return "\n".join(parts)


def generate(data, only):
    rotations = {}
    for label,n,*rotation in read(data/"catalogue.txt"):
        assert (label,n) not in rotations
        rotations[label,n] = rotation
    graphs = {}
    seen = set()
    counts = Counter()
    output = ["import ThreeTurnCharges", "",
              "/-!",
              "# Kernel replay of the ordinary charge certificates", "",
              "Generated by replay_charges.py from catalogue.txt and strips.txt.",
              "Every edge lists its ordered endpoints and its two triangle labels.",
              "Repeated side indices denote singletons. The three cycle words per",
              "selection are checked separately by expansion.py.", "",
              "The dual edge data were derived from Brendan D. McKay's collection",
              "https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html",
              "under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.",
              "-/", "",
              "namespace ThreeTurnCharges.Catalogue", "",
              "set_option maxRecDepth 4000", "set_option maxHeartbeats 4000000", ""]
    for label,n,f,*body in read(data/"strips.txt"):
        if only and (label,n,f) != (427,44,20):
            continue
        assert (label,n,f) not in seen
        seen.add((label,n,f))
        assert body and len(body) % 5 == 0
        rows = list(zip(body[::5],body[1::5]))
        if (label,n) not in graphs:
            graphs[label,n] = Surface(n, rotations[label,n])
            output.append(graph_section(label,n,graphs[label,n]))
        output.append(opening_section(label,n,f,graphs[label,n],rows,counts))
    totals = (len(graphs),len(seen),counts["selections"])
    assert totals == ((1,1,18) if only else (31,84,2375)), totals
    output.append("end ThreeTurnCharges.Catalogue\n")
    return "\n".join(output), totals, counts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions for input checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data",type=Path,help="Directory containing catalogue.txt and strips.txt")
    parser.add_argument("--only-427",action="store_true",help="Emit only order 44, record 427, opening 20")
    args = parser.parse_args()
    text, totals, counts = generate(args.data,args.only_427)
    sys.stdout.buffer.write(text.encode("utf-8"))
    print("Graphs, openings, choices",*totals,"steps",counts["additions"],
          "probes",counts["probes"],file=sys.stderr)
