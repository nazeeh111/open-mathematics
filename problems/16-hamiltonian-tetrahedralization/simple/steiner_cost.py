"""Minimum repeat cost of a spanning walk on the graph of facets avoiding an apex."""

import argparse
from collections import Counter, deque
from functools import reduce
from itertools import combinations
import json
from pathlib import Path
from time import monotonic

from cone import incidence


def components(n, edges):
    neighbors = [[] for _ in range(n)]
    for a, b in edges:
        neighbors[a].append(b)
        neighbors[b].append(a)
    unseen = set(range(n))
    parts = []
    while unseen:
        start = unseen.pop()
        part = {start}
        queue = [start]
        while queue:
            for nxt in neighbors[queue.pop()]:
                if nxt in unseen:
                    unseen.remove(nxt)
                    part.add(nxt)
                    queue.append(nxt)
        parts.append(part)
    return parts


def minimum_components(n, edges):
    """Exhaust parity-feasible edge sets; isolated vertices count as components."""
    if n < 1 or len(components(n, edges)) != 1:
        raise ValueError("expected a connected graph")
    best = n
    for mask in range(1 << len(edges)):
        selected = [e for i, e in enumerate(edges) if mask & (1 << i)]
        odds = set()
        for a, b in selected:
            odds.symmetric_difference_update((a, b))
        if len(odds) <= 2:
            best = min(best, len(components(n, selected)))
            if best == 1:
                break
    return best - 1


def walks_oracle(n, edges):
    """0-1 shortest walks, paying one each time a used edge is traversed."""
    adjacency = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        adjacency[a].append((b, 1 << i))
        adjacency[b].append((a, 1 << i))
    initial = [(i, 1 << i, 0) for i in range(n)]
    distance = dict.fromkeys(initial, 0)
    pending = deque((0, state) for state in initial)
    while pending:
        cost, state = pending.popleft()
        if cost != distance[state]:
            continue
        current, visited, used = state
        if visited == (1 << n) - 1:
            return cost
        for other, bit in adjacency[current]:
            repeat = int(bool(used & bit))
            nxt = (other, visited | (1 << other), used | bit)
            d = cost + repeat
            if nxt not in distance or d < distance[nxt]:
                distance[nxt] = d
                (pending.append if repeat else pending.appendleft)((d, nxt))
    raise ValueError("expected a connected graph")


def facet_graph(facets, apex):
    owners, incident = incidence(facets)
    faces = sorted(set(range(len(facets))) - incident[apex])
    index = {face: i for i, face in enumerate(faces)}
    edges = [(index[a], index[b]) for a, b in owners.values() if a in index and b in index]
    return faces, edges


def bounded_cost(n, edges, budget, deadline=None):
    """SAT for multiplicities 0,1,2, with a connected support and at most two odds."""
    import z3
    once = [z3.Bool(f"once_{i}") for i in range(len(edges))]
    twice = [z3.Bool(f"twice_{i}") for i in range(len(edges))]
    used = [z3.Or(a, b) for a, b in zip(once, twice)]
    solver = z3.SolverFor("QF_FD")
    solver.add(*(z3.Not(z3.And(a, b)) for a, b in zip(once, twice)))
    if twice:
        solver.add(z3.PbLe([(v, 1) for v in twice], budget))
    odd = []
    for v in range(n):
        adjacent = [i for i, e in enumerate(edges) if v in e]
        if adjacent:
            odd.append(reduce(z3.Xor, [once[i] for i in adjacent]))
            solver.add(z3.Or(*[used[i] for i in adjacent]))
    if odd:
        solver.add(z3.PbLe([(v, 1) for v in odd], 2))
    while True:
        if deadline is not None:
            left = int(1000 * (deadline - monotonic()))
            if left < 1:
                return "unknown", None
            solver.set(timeout=left)
        result = solver.check()
        if result != z3.sat:
            return str(result), None
        model = solver.model()
        multiplicities = [1 if z3.is_true(model.eval(x)) else
                          2 if z3.is_true(model.eval(y)) else 0 for x, y in zip(once, twice)]
        support = [e for e, count in zip(edges, multiplicities) if count]
        parts = components(n, support)
        if len(parts) == 1:
            degrees = Counter(v for e, count in zip(edges, multiplicities) for _ in range(count) for v in e)
            assert sum(d % 2 for d in degrees.values()) <= 2
            assert multiplicities.count(2) <= budget
            return "sat", multiplicities
        for part in parts:
            boundary = [x for x, (a, b) in zip(used, edges) if (a in part) != (b in part)]
            solver.add(z3.Or(*boundary))


def check_small():
    catalogs = {}
    for n in range(1, 6):
        available = list(combinations(range(n), 2))
        counts = Counter()
        for mask in range(1 << len(available)):
            edges = [e for i, e in enumerate(available) if mask & (1 << i)]
            if len(components(n, edges)) != 1:
                continue
            cost = minimum_components(n, edges)
            assert walks_oracle(n, edges) == cost
            counts[cost] += 1
        catalogs[n] = dict(sorted(counts.items()))

    from check import truncate
    points = [(0,0,0), (3,0,0), (3,3,0), (0,3,0), (1,1,3)]
    facets = [[0,1,2,3]] + [[4, i, (i+1)%4] for i in range(4)]
    faces, edges = facet_graph(facets, 4)
    direct = minimum_components(len(faces), edges)
    _, truncated, _ = truncate(points, facets, set(range(4)))
    _, incident = incidence(truncated)
    apex, = (v for v, group in incident.items() if len(group) == 4)
    faces, edges = facet_graph(truncated, apex)
    cut = minimum_components(len(faces), edges)
    assert cut == walks_oracle(len(faces), edges) == 2 and direct == 0
    return {"connected_labeled_graphs_by_repeat_cost": catalogs, "pyramid_apex": direct,
            "truncated_pyramid_exceptional_apex": cut, "truncated_apex_label": apex}


def euler_walk(n, edges, counts):
    neighbors = [[] for _ in range(n)]
    for (a, b), d in zip(edges, counts):
        for copy in range(d):
            label = (a, b, copy)
            neighbors[a].append((b, label))
            neighbors[b].append((a, label))
    odds = [i for i, row in enumerate(neighbors) if len(row) % 2]
    stack = [odds[0] if odds else 0]
    walk = []
    taken = set()
    while stack:
        v = stack[-1]
        if not neighbors[v]:
            walk.append(stack.pop())
            continue
        w, label = neighbors[v].pop()
        if label not in taken:
            taken.add(label)
            stack.append(w)
    walk.reverse()
    seen_edges = Counter(tuple(sorted((a, b))) for a, b in zip(walk, walk[1:]))
    assert set(walk) == set(range(n))
    assert seen_edges == {tuple(sorted(e)): d for e, d in zip(edges, counts) if d}
    return walk


def exact_apex(facets, apex, seconds):
    faces, edges = facet_graph(facets, apex)
    deadline = None if seconds is None else monotonic() + seconds
    for k in range(len(faces)):
        status, counts = bounded_cost(len(faces), edges, k, deadline)
        if status == "unsat":
            continue
        if status != "sat":
            return {"apex": apex, "status": status, "lower_bound": k}
        assert counts.count(2) == k
        walk = euler_walk(len(faces), edges, counts)
        return {"apex": apex, "status": status, "minimum": k,
                "face_walk": [faces[i] for i in walk]}
    raise AssertionError("doubling a spanning tree must suffice")


def fixture84_orbits(facets):
    def rotate(v):
        return (v + 1) % 4 if v < 4 else 4 + (v - 4 + 20) % 80
    sphere = {tuple(sorted(f)) for f in facets}
    assert len(sphere) == 164 and set().union(*sphere) == set(range(84))
    assert {tuple(sorted(map(rotate, f))) for f in facets} == sphere
    orbits = []
    for v in [0, *range(4, 24)]:
        orbit = [v]
        for _ in range(3):
            orbit.append(rotate(orbit[-1]))
        assert rotate(orbit[-1]) == v
        orbits.append(orbit)
    assert len(set().union(*orbits)) == 84
    return orbits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("polytope", nargs="?", type=Path)
    group.add_argument("--fixture84", action="store_true",
                       help="check the symmetries and price every apex of the 84-point fixture")
    parser.add_argument("--apex", type=int)
    parser.add_argument("--timeout", type=float, help="seconds per apex, including all budgets")
    args = parser.parse_args()
    if args.polytope is None and not args.fixture84:
        print(json.dumps(check_small(), indent=2))
        return
    source = (Path(__file__).resolve().parents[1] / "hard-instance" / "polytope.json"
              if args.fixture84 else args.polytope)
    data = json.loads(source.read_text())
    facets = data["facets"] if isinstance(data, dict) else data
    _, incident = incidence(facets)
    if args.fixture84 and args.apex is None:
        orbits = fixture84_orbits(facets)
    else:
        orbits = [[i] for i in ([args.apex] if args.apex is not None else sorted(incident))]
    for orbit in orbits:
        result = exact_apex(facets, orbit[0], args.timeout)
        if len(orbit) > 1:
            result["apex_orbit"] = orbit
        print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
