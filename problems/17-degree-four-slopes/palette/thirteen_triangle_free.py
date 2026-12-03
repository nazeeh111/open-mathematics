"""Verify the 13-vertex triangle-free quartic catalogue and five-slope witnesses."""
import argparse
from itertools import combinations
import json
from pathlib import Path

from maximal_deficient import connected
from nine_vertices import check
from small_quartic_graphs import isomorphism_count, signatures


def graph_key(edges):
    masks = [0]*13
    for u, v in edges:
        assert 0 <= u < v < 13 and not (masks[u] >> v) & 1
        masks[u] |= 1 << v
        masks[v] |= 1 << u
    assert connected(masks) and all(m.bit_count() == 4 for m in masks)
    assert not any(masks[u] & masks[v] for u, v in edges)
    marks = signatures(masks)
    return masks, marks, sorted(marks)


def equivalent(left, right):
    a, m, x = left
    b, n, y = right
    return x == y and isomorphism_count(a, b, m, n, first_only=True)


def eligible_pairs(edges):
    triangles = [set(combinations(t, 2)) for t in combinations(range(12), 3)
                 if all(pair in edges for pair in combinations(t, 2))]
    for e, f in combinations(sorted(edges), 2):
        ends = set(e+f)
        if len(ends) != 4:
            continue
        removed = {e, f}
        if any(not t & removed for t in triangles):
            continue
        remaining = edges-removed
        if not any(pair in remaining for pair in combinations(sorted(ends), 2)):
            yield e, f


def extensions(predecessors):
    for graph in predecessors:
        edges = {tuple(sorted(e)) for e in graph}
        for e, f in eligible_pairs(edges):
            yield sorted((edges-{e, f}) | {(u,12) for u in e+f})


def verify(predecessors=None):
    records = Path(__file__).with_name('thirteen-triangle-free.jsonl')
    reps = []
    for line in records.read_text().splitlines():
        record = json.loads(line)
        edges, points = record['edges'], record['points']
        assert len(points) == 13
        check(points, edges)
        key = graph_key(edges)
        assert not any(equivalent(key, other) for other in reps)
        reps.append(key)
    assert len(reps) == 31
    print("Verified 31 pairwise nonisomorphic graphs and their five-slope drawings.")
    if predecessors is not None:
        seen = set()
        for edges in extensions(predecessors):
            key = graph_key(edges)
            seen.add(next(i for i, other in enumerate(reps) if equivalent(key, other)))
        assert seen == set(range(len(reps)))
        print("All extensions from the twelve-vertex catalogue match the certificates.")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--regenerate', action='store_true', help='rebuild the full predecessor catalogue')
    args = parser.parse_args()
    if args.regenerate:
        from twelve_quartic import representatives
        verify(representatives())
    else:
        verify()
