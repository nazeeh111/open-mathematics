"""Check the port-component criterion at every connected subset of the sink fixture."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def parts(vertices, edges):
    remaining = set(vertices)
    result = []
    while remaining:
        seen = {remaining.pop()}
        while True:
            neighbors = {w for e in edges if seen.intersection(e) for w in e}
            new = neighbors.intersection(remaining)
            if not new:
                break
            remaining -= new
            seen |= new
        result.append(frozenset(seen))
    return result


def replay():
    cells = list(map(frozenset, json.loads(Path(__file__).with_name(
        'trail-sink.json').read_text())['cells']))
    all_cells = set(range(len(cells)))
    dual = [e for e in combinations(sorted(all_cells), 2)
            if len(cells[e[0]] & cells[e[1]]) == 3]
    triangles = Counter(f for t in cells for f in combinations(sorted(t), 3))
    boundary = {e for f, n in triangles.items() if n == 1 for e in combinations(f, 2)}
    axes = {e for t in cells for e in combinations(sorted(t), 2)} - boundary
    circles = [[i for i, t in enumerate(cells) if set(a) <= t] for a in axes]
    counts = Counter()
    for size in range(1, len(cells)):
        for inside in combinations(sorted(all_cells), size):
            if len(parts(inside, dual)) != 1:
                continue
            outside = all_cells.difference(inside)
            ports = [e for e in dual if len(outside.intersection(e)) == 1]
            joins = []
            for circle in circles:
                cycle_edges = [e for e in dual if set(e) <= set(circle)]
                for arc in parts(outside.intersection(circle), cycle_edges):
                    ends = [e for e in ports if e in cycle_edges and arc.intersection(e)]
                    if ends:
                        assert len(ends) == 2
                        joins.append(tuple(ends))
            expected = {frozenset(e for e in ports if comp.intersection(e))
                        for comp in parts(outside, dual)}
            assert set(parts(ports, joins)) == expected
            counts[len(expected)] += 1
    return dict(sorted(counts.items()))


if __name__ == '__main__':
    print(replay())
