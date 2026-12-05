"""Exact port-to-port path maxima for the recursively substituted protected disk."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
find_path = run_path(str(ROOT / "degree4/deletion84.py"))["local_path"]
mckay = run_path(str(ROOT / "hard-instance/generate.py"))["mckay_sphere"]


def base_routes():
    cap, *facets = map(frozenset, mckay()[0])
    ports = {i: f & cap for i, f in enumerate(facets) if len(f & cap) == 2}
    assert len(facets) == 37 and len(ports) == 3
    result = {}
    for a, b in combinations(ports, 2):
        for missing in [(), *((v,) for v in range(37))]:
            if a in missing or b in missing:
                continue
            ids = [i for i in range(37) if i not in missing]
            adj = tuple(tuple(j for j, t in enumerate(ids) if len(facets[i] & facets[t]) == 2)
                        for i in ids)
            path = find_path(adj, ids.index(a), ids.index(b))
            if path is None:
                continue
            # The first search (no omission) exhausted the spanning case.
            assert len(path) == 36 and len(missing) == 1
            route = [facets[ids[j]] for j in path]
            result[ports[a], ports[b]] = route
            result[ports[b], ports[a]] = route[::-1]
            break
    assert len(result) == 6
    return cap, facets, result


def check_disk(cap, facets, routes):
    edge_count = Counter(frozenset(e) for f in facets for e in combinations(f, 2))
    assert set(edge_count.values()) == {1, 2}
    assert {e for e, n in edge_count.items() if n == 1} == set(map(frozenset, combinations(cap, 2)))
    neighbors = defaultdict(set)
    for a, b in edge_count:
        neighbors[a].add(b)
        neighbors[b].add(a)
    assert all(not set.intersection(*(neighbors[v] for v in f)) for f in facets)
    assert len(facets) == len(set(facets))
    for (entry, exit_side), row in routes.items():
        assert entry <= row[0] and exit_side <= row[-1]
        assert set(row) <= set(facets) and len(row) == len(set(row))
        assert all(len(f & g) == 2 for f, g in pairwise(row))


def second_level(cap, facets, base):
    fresh = max(set().union(*facets)) + 1
    interior = sorted(set().union(*facets) - cap)
    children, all_faces = {}, []
    for f in facets:
        labels = dict(zip(sorted(cap), sorted(f)))
        labels.update(zip(interior, range(fresh, fresh + len(interior))))
        fresh += len(interior)
        def mapped(t):
            return frozenset(labels[v] for v in t)
        all_faces.extend(mapped(t) for t in facets)
        children[f] = {(mapped(a), mapped(b)): [mapped(t) for t in row]
                       for (a,b), row in base.items()}
    out = {}
    for (entry, exit_side), old in base.items():
        row = []
        for i, f in enumerate(old):
            left = f & old[i-1] if i else entry
            right = f & old[i+1] if i+1 < len(old) else exit_side
            row.extend(children[f][left,right])
        out[entry,exit_side] = row
    assert len(all_faces) == 37**2 and all(len(row) == 36**2 for row in out.values())
    assert len(set().union(*all_faces)) == (37**2+5)//2
    return all_faces, out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--epsilon", type=Fraction, default=Fraction(1, 2),
                        help="transit fraction requested, e.g. 1/10; computes the least depth")
    args = parser.parse_args()
    if not 0 < args.epsilon < 1:
        parser.error("require 0 < epsilon < 1")
    cap, facets, routes = base_routes()
    check_disk(cap, facets, routes)
    all_faces, composite = second_level(cap, facets, routes)
    check_disk(cap, all_faces, composite)
    print("Base: exact maximum 36/37 for every pair of distinct ports.")
    print("Level two: 687 vertices, 1369 facets; all six directed routes visit 1296 distinct facets.")
    # At any depth, attach external stubs to the two specified path ends.
    # A visited child uses a positive even number of its three contacts,
    # hence exactly two, and appears in a single contiguous interval.
    # Its contraction gives a simple port-to-port path on the 37-node disk.
    # Conversely each step in the 36-node witness can be replaced by the
    # optimal child path between its prescribed contacts. Both bounds multiply.
    n, used, total = 0, 1, 1
    while used * args.epsilon.denominator > total * args.epsilon.numerator:
        n += 1
        used *= 36
        total *= 37
    print(f"Least depth with (36/37)^r <= {args.epsilon}: {n}.")


if __name__ == "__main__":
    main()
