"""Generate Lean certificates for the type-2 openings of interior.txt.

Supply the directory containing catalogue.txt and interior.txt. Redirect
stdout to InteriorCatalogue.lean. The Lean checker tests the supplied
implications and both incidence counts at the two density exceptions.
Validation of the cycles and admissible expansions belongs to inside.py.
"""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys


def records(path):
    with path.open(encoding="ascii") as stream:
        for line in stream:
            yield tuple(map(int, line.split()))


class Surface:
    """Recover the triangle at each dual node and both owners of each side."""

    def __init__(self, graph):
        n = len(graph)
        self.graph = graph
        successor = {}
        for u, row in enumerate(graph):
            assert len(row) == len(set(row)) == 3 and u not in row
            for j, v in enumerate(row):
                assert 0 <= v < n and u in graph[v]
                successor[v, u] = u, row[(j+1) % 3]
        darts = [(u, v) for u, row in enumerate(graph) for v in row]
        site, degree = {}, []
        for start in darts:
            if start in site:
                continue
            current, ring = start, set()
            while current not in site:
                site[current] = len(degree)
                assert current[0] not in ring
                ring.add(current[0])
                current = successor[current]
            assert current == start and len(ring) >= 4
            degree.append(len(ring))
        assert 2*len(degree) == n+4
        self.fours = {x for x, d in enumerate(degree) if d == 4}
        self.faces = [frozenset(site[u, v] for v in row) for u, row in enumerate(graph)]
        assert len(set(self.faces)) == n and all(len(t) == 3 for t in self.faces)
        self.owners = [(u, v) for u, v in darts if u < v]
        self.sides = []
        self.poles = []
        for a, b in self.owners:
            x, y = sorted((site[a, b], site[b, a]))
            assert x < y and self.faces[a] & self.faces[b] == {x, y}
            self.sides.append((x, y))
            self.poles.append(tuple(sorted(self.faces[a] ^ self.faces[b])))
        assert len(set(self.sides)) == 3*n//2
        assert max(n, len(degree)) <= 256

    def expand(self, e, width):
        """Insert a ladder with the left column at the original labels."""
        assert width in (3, 5) and 0 <= e < len(self.sides)
        a, b = self.owners[e]
        n = len(self.graph)
        columns = [(a, b)] + [(n+2*j, n+2*j+1) for j in range(width-1)]
        graph = [list(t) for t in self.graph] + [[None]*3 for _ in range(2*width-2)]
        for r, step in enumerate((1, -1)):
            root = columns[0][r]
            original = self.graph[root]
            rung = original.index(columns[0][1-r])
            left, right = (rung-step) % 3, (rung+step) % 3
            tail = graph[original[right]]
            tail[tail.index(root)] = columns[-1][r]
            for k, column in enumerate(columns):
                row = graph[column[r]]
                row[rung] = column[1-r]
                row[left] = original[left] if k == 0 else columns[k-1][r]
                row[right] = original[right] if k == width-1 else columns[k+1][r]
        return Surface(graph), columns

    def eligible(self, f):
        rim = self.faces[f]
        avoid = self.fours - rim
        allowed = set()
        for i, side in enumerate(self.sides):
            assert (set(side) <= rim) == (f in self.owners[i])
            if f not in self.owners[i] and avoid.isdisjoint(side):
                allowed.add(i)
        return allowed


def cases(data):
    graphs = {}
    for a, n, *rot in records(data / "catalogue.txt"):
        assert len(rot) == 3*n and (a, n) not in graphs
        graphs[a, n] = [rot[i:i+3] for i in range(0, len(rot), 3)]
    openings = {}
    for a, n, e, width, f, extra, kind, *body in records(data / "interior.txt"):
        records_at_f = openings.setdefault((a, n, e, width, f), {})
        assert extra not in records_at_f and kind in (1, 2)
        records_at_f[extra] = kind, body
    for key, branches in openings.items():
        a, n, e, width, f = key
        assert branches[-1][0] == 2
        template, columns = Surface(graphs[a, n]).expand(e, width)
        strip = set().union(*columns)
        assert f in (strip if width == 3 else columns[2])
        fixed = set(branches) - {-1}
        for extra in fixed:
            assert 0 <= extra < len(template.sides)
            assert strip.isdisjoint(template.owners[extra])
        for extra, (kind, body) in branches.items():
            if kind == 1:
                continue
            assert body and len(body) % 5 == 0
            rows = list(zip(body[::5], body[1::5]))
            assert len(set(rows)) == len(rows)
            board, groups, exempt = template, [], set()
            if extra != -1:
                board, _ = template.expand(extra, 3)
            elif len(fixed) == 6:
                assert key in ((20595, 48, 28, 3, 49), (20595, 48, 28, 5, 51))
                assert fixed == {4, 5, 10, 11, 13, 14}
                # At sides 16 and 17 the separate strip argument ensures
                # availability upon expansion, so a blocked one is fixed.
                exempt = fixed | {16, 17}
                groups = [set(range(1, 11)) | set(range(14, 18)), set(range(2, 18))]
            yield (*key, extra), board, rows, groups, exempt


def refutation(s, f, pool):
    """Two shortest paths between opposite charges on one side."""
    rim = s.faces[f]
    arcs, by_site = {}, {}
    for i in sorted(pool):
        for b, x in enumerate(s.sides[i]):
            u = 2*i+b
            arcs[u] = []
            if x in rim:
                arcs[u].append(u ^ 1)
            else:
                by_site.setdefault(x, []).append(u)
    faces = set(s.faces)
    for literals in by_site.values():
        for u, v in combinations(literals, 2):
            i, j = u//2, v//2
            consecutive = not set(s.owners[i]).isdisjoint(s.owners[j])
            assert consecutive == (frozenset(s.sides[i]+s.sides[j]) in faces)
            if not consecutive:
                arcs[u].append(v ^ 1)
                arcs[v].append(u ^ 1)

    def path(start):
        queue, parent = [start], {start: None}
        for u in queue:
            for v in arcs[u]:
                if v == start ^ 1:
                    inner = []
                    while u != start:
                        inner.append(u)
                        u = parent[u]
                    return inner[::-1]
                if v not in parent:
                    queue.append(v)
                    parent[v] = u
        return None

    best = None
    for i in sorted(pool):
        p = path(2*i)
        if p is None:
            continue
        q = path(2*i+1)
        if q is not None and (best is None or len(p)+len(q) < len(best[1])+len(best[2])):
            best = i, p, q
    return best


def force(s, f, rows, groups):
    eligible = s.eligible(f)
    partners = [set() for _ in s.sides]
    forced = set()
    for i, j in rows:
        assert i <= j and {i, j} <= eligible
        if i == j:
            forced.add(i)
        else:
            partners[i].add(j)
            partners[j].add(i)

    @lru_cache(None)
    def test(pool):
        if any(group <= pool for group in groups):
            return "dense"
        return refutation(s, f, pool)

    steps = []
    while (end := test(frozenset(forced))) is None:
        before = len(forced)
        for i in sorted(eligible-forced):
            if partners[i] <= forced:
                continue
            reason = test(frozenset(forced | partners[i]))
            if reason is not None:
                steps.append((i, reason))
                forced.add(i)
                if test(frozenset(forced)) is not None:
                    break
        if len(forced) <= before:
            raise ValueError("Could not finish the inference trace.")
    return steps + [(None, end)]


def pack(pairs):
    return hex(int.from_bytes(bytes(x for pair in pairs for x in pair), "little"))


def mask(indices):
    return hex(sum(1 << i for i in set(indices)))


def notation(test):
    if test == "dense":
        return ".dense"
    i, p, q = test
    return f"(.paths {i} {p} {q})"


def tag(key):
    a, n, e, w, f, h = key
    return f"N{n}R{a}L{e}W{w}F{f}" + ("" if h == -1 else f"H{h}")


def entry(key, s, rows, groups, fixed, steps):
    name = tag(key)
    rim = s.faces[key[4]]
    lines = [f"namespace {name}", "", "def board : Board where",
             f"  n := {len(s.sides)}",
             "  ends := "+pack(s.sides), "  faces := "+pack(s.owners),
             "  rim := "+mask(rim), "  avoid := "+mask(s.fours-rim)]
    if groups:
        listing = []
        for group in groups:
            sites = sorted({v for i in group for v in s.sides[i]})
            listing.append(f"⟨{sites}, {sorted(group)}⟩")
        lines.extend(["  poles := "+pack(s.poles), "  fixed := "+mask(fixed),
                      "  groups := [\n    "+",\n    ".join(listing)+"]"])
    lines += ["", "def rows : Nat := "+mask(len(s.sides)*i+j for i, j in rows),
              "", "def trace : Trace :="]
    for i, reason in steps:
        if i is None:
            lines.append("  .done "+notation(reason))
        else:
            lines.append(f"  .force {i} {notation(reason)} <|")
    lines += ["", "theorem checked : check board rows (seed board rows) trace = true := rfl", ""]
    if groups:
        lines += ["theorem bothGroups : board.groups.all (excess board (fun _ => true)) = true := rfl",
                  "#print axioms bothGroups", "",
                  "theorem available (g : Realization) (law : Angles board g) (extreme : Extremes board g) :",
                  "    Common board rows g := force_sound trace checked g law (fun _ => extreme)"]
    else:
        lines += ["theorem available (g : Realization) (law : Angles board g) :",
                  "    Common board rows g := angles_only trace checked rfl g law"]
    lines += ["", "#print axioms available", "", f"end {name}", ""]
    return "\n".join(lines)


def generate(data, sample=False):
    parts = ["import InteriorCharges", "", "/-!",
             "# Charge proofs for openings inside odd strips", "",
             "Generated from catalogue.txt and interior.txt by replay_interior.py.",
             "N, R, L, W, F and optional H denote order, record, marked link,",
             "width, opening and extra link. The two data bytes for side i are",
             "at positions 2i and 2i+1 from the least significant end. Each row",
             "(i,j) sets bit n*i+j, where n is the number of sides of the board.",
             "The path lists give the intermediate literals in order. The two",
             "opposite endpoint literals on the named side are implicit.", "",
             "The edge tables were derived from Brendan D. McKay's collection",
             "https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html",
             "under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.",
             "-/", "", "namespace InteriorCharges.Catalogue", "",
             "set_option maxHeartbeats 4000000", "set_option maxRecDepth 30000", ""]
    counts = Counter()
    for key, s, rows, groups, fixed in cases(data):
        if sample and not (groups or key[-1] != -1 or key in ((9, 54, 41, 5, 56, -1), (5, 54, 42, 3, 55, -1))):
            continue
        trace = force(s, key[4], rows, groups)
        counts["main" if key[-1] == -1 else "child"] += 1
        counts["selections"] += len(rows)
        counts["forced"] += len(trace)-1
        counts["singletons"] += sum(i == j for i, j in rows)
        for _, reason in trace:
            if reason == "dense":
                counts["dense"] += 1
            else:
                counts["path pairs"] += 1
                counts["arcs"] += len(reason[1])+len(reason[2])+2
        parts.append(entry(key, s, rows, groups, fixed, trace))
    assert counts["child"] == 4 and counts["dense"] == 2
    if sample:
        assert counts["main"] == 4
    else:
        assert counts["main"] == 350 and counts["selections"] == 14098
        assert counts["forced"] == 2985
    parts.append("end InteriorCharges.Catalogue\n")
    return "\n".join(parts).encode("utf-8"), counts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path, help="Directory containing catalogue.txt and interior.txt")
    parser.add_argument("--sample", action="store_true", help="Two dense cases, four children, the largest table and a high-index trace")
    args = parser.parse_args()
    source, totals = generate(args.data, args.sample)
    print(dict(totals), file=sys.stderr)
    sys.stdout.buffer.write(source)
