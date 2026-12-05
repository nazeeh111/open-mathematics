"""Build the p-path seed, certify its nonendpoint cover, and verify its boundary routes."""
import argparse
from collections import Counter
from itertools import combinations, groupby, pairwise
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
templates = run_path(str(HERE / "traceable-boundary-example.py"))


def build(p):
    if p < 1:
        raise ValueError("p must be positive")
    m = 3 * p + 2
    # Top, then bottom in reverse order; rungs close the cycle at both ends.
    cycle = [*range(m), *range(2*m-1, m-1, -1)]
    cuts = {3*k + 1 for k in range(p)}
    start = cycle.index(min(cuts)) + 1
    segments = [[]]
    for site in cycle[start:] + cycle[:start]:
        segments[-1].append(site)
        if site in cuts:
            segments.append([])
    segments.pop()
    assert len(segments) == p
    used = {site: set() for site in cycle}
    for row in segments:
        for a, b in pairwise(row):
            used[a].add(b)
            used[b].add(a)
    terminals = {site for site, neighbors in used.items() if len(neighbors) == 1}
    assert len(terminals) == 2*p
    host = [frozenset((j, (j+1)%m, m+layer)) for layer in range(2) for j in range(m)]
    end = templates["terminal"]()
    mid = dict(enumerate(map(frozenset, templates["TRANSIT"])))
    end_keys, end_ports, end_path = templates["profile"](end, 17)
    _, mid_ports, mid_path = templates["profile"](mid, 18)
    assert all(not end_path(a, b) for a in end_ports for b in end_ports if a < b)
    assert [(a,b) for a in mid_ports for b in mid_ports if a < b and mid_path(a,b)] == [(15,21)]
    possible = {v for v in end_keys if v != 21 and end_path(21,v)}
    end_route = end_path(21, min(possible))
    mid_route = mid_path(15,21)
    rows = {site: {} for site in cycle}
    facets, forbidden = [], []
    label = m+2
    for site, face in enumerate(host):
        neighbors = {other for other, f in enumerate(host) if other != site and len(face & f) == 2}
        keep = sorted(used[site])
        omit = sorted(neighbors - used[site])
        if site in terminals:
            assert keep[0] not in terminals and sum(w not in terminals for w in omit) == 1
            sphere, cap = end, 17
            ports = [21, *sorted(set(end_ports)-{21})]
            local_indices = end_route
        else:
            sphere, cap = mid, 18
            ports = [15,21,22]
            local_indices = mid_route
        labels = {}
        for neighbor, port in zip(keep + omit, ports):
            v, = sphere[cap] - sphere[port]
            labels[v], = face - host[neighbor]
        assert len(labels) == 3
        internal = sorted(set.union(*(set(t) for t in sphere.values())) - set(labels))
        labels.update(zip(internal,range(label,label+len(internal))))
        label += len(internal)
        index = {}
        for i in sorted(set(sphere) - {cap}):
            index[i] = len(facets)
            if site not in terminals or i not in possible:
                forbidden.append(index[i])
            facets.append(frozenset(labels[v] for v in sphere[i]))
        route = [index[i] for i in local_indices]
        rows[site][keep[0]] = route
        if len(keep) == 2:
            rows[site][keep[1]] = route[::-1]
    paths = []
    for segment in segments:
        row = rows[segment[0]][segment[1]][::-1]
        path = list(row)
        for prev, site in pairwise(segment):
            path.extend(rows[site][prev])
        paths.append(path)
    assert len(facets) == 174*p + 92 == 2*label-4
    assert len(forbidden) == 126*p + 92
    assert sorted(v for path in paths for v in path) == list(range(len(facets)))
    assert all(len(facets[a] & facets[b]) == 2 for path in paths for a,b in pairwise(path))
    assert set().union(*(facets[i] for i in forbidden)) == set(range(label))
    return dict(facets=facets, paths=paths, nonendpoints=forbidden)


def decorate(seed):
    """Realize the 25-vertex substitution and exhibit a (p+1)-path cone."""
    facets = seed["facets"]
    paths = [[facets[i] for i in row] for row in seed["paths"]]
    label = len(set().union(*facets))
    marked = [facets[i] for i in seed["nonendpoints"]]
    outer, ports, stacks = {}, {}, {}
    expand = run_path(str(HERE / "traceable-cover.py"))["expand"]

    def octa(face):
        nonlocal label
        base = sorted(face)
        tips = list(range(label, label + 3))
        label += 3
        return {mask: frozenset(tips[j] if mask & (1 << j) else base[j] for j in range(3))
                for mask in range(1, 8)}

    for face in marked:
        patch = octa(face)
        outer[face] = list(patch.values())
        majority = [patch[7]]
        for mask in (1,2,4):
            sub = octa(patch[mask])
            ports[patch[mask]] = list(sub.values())
            majority.extend(sub[k] for k in (1,2,4,7))
        assert len(majority) == 13
        for t in majority:
            stacks[t] = [frozenset((*edge, label)) for edge in combinations(sorted(t), 2)]
            label += 1

    for substitutions in [outer, ports, stacks]:
        paths = [expand(row, substitutions) for row in paths]
    walked = [t for row in paths for t in row]
    p = len(paths)
    assert len(walked) == len(set(walked)) == 2*label-4
    assert label == 3237*p+2348

    # Removing the triangles incident to q breaks a path into its remaining
    # runs. An internal transition contributes one new run at exactly the
    # vertex of the preceding triangle absent from the following one.
    counts = Counter({q: p for q in range(label)})
    for row in paths:
        counts.subtract(row[0])
        for a,b in pairwise(row):
            counts.update(a-b)
    apex = min(range(label), key=lambda q: counts[q])
    runs = [list(group) for row in paths for keep, group in groupby(row, lambda t: apex not in t)
            if keep]
    assert len(runs) == counts[apex] == p + 1
    assert all(len((a|{apex}) & (b|{apex})) == 3 for row in runs for a,b in pairwise(row))
    return label, apex, [len(row) for row in runs]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", nargs="*", type=int, default=[1,2,3])
    for p in parser.parse_args().p:
        result = build(p)
        order, apex, runs = decorate(result)
        print(f"p={p}: {len(result['facets'])} seed facets, {len(result['nonendpoints'])} "
              f"nonendpoint facets, path orders {[len(row) for row in result['paths']]}; "
              f"{order} decorated vertices, apex {apex} cone orders {runs}")
