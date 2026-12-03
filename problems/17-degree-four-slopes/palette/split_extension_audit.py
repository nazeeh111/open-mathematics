"""Exact fixed-position inverse splits on the published twelve-vertex witnesses."""
from itertools import combinations, product
import json
from math import gcd
from pathlib import Path

from thirteen_triangle_free import eligible_pairs, equivalent, graph_key
from nine_vertices import check
from twelve_quartic import representatives

DIRECTIONS = ((0, 1), (1, 0), (1, 1), (1, 2), (1, 3))


def diff(a, b):
    return a[0]-b[0], a[1]-b[1]


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def centers(points, ends):
    candidates = set()
    for u, v in combinations(ends, 2):
        p, q = points[u], points[v]
        for d, e in product(DIRECTIONS, repeat=2):
            w = det(d, e)
            if not w:
                continue
            t = det(diff(q, p), e)
            x, y = w*p[0]+t*d[0], w*p[1]+t*d[1]
            factor = gcd(gcd(x, y), w)
            if w < 0:
                factor = -factor
            candidates.add((x//factor, y//factor, w//factor))
    return candidates


def extensions_at(points, new_edges, e, f):
    star = crossing = False
    for x, y, w in centers(points, e+f):
        scaled = [(w*a, w*b) for a, b in points]
        z = (x, y)
        if not all(any(det(diff(z, scaled[u]), d) == 0 for d in DIRECTIONS) for u in e+f):
            continue
        try:
            check(scaled+[z], new_edges)
        except AssertionError:
            continue
        star = True
        # The checker already excludes endpoints and same-ray neighbors.
        # Collinearity therefore puts z strictly between each paired set.
        if all(det(diff(scaled[u], z), diff(scaled[v], z)) == 0 for u,v in (e,f)):
            crossing = True
            break
    return star, crossing


def audit(graphs):
    folder = Path(__file__).resolve().parent
    drawings = (folder/'twelve-quartic-points.jsonl').read_text().splitlines()
    targets = [graph_key(json.loads(line)['edges']) for line in
               (folder/'thirteen-triangle-free.jsonl').read_text().splitlines()]
    eligible = stars = crossings = 0
    star_classes, crossing_classes = set(), set()
    for graph, raw in zip(graphs, drawings, strict=True):
        edges = {tuple(sorted(edge)) for edge in graph}
        points = json.loads(raw)
        check(points, edges)
        for e, f in eligible_pairs(edges):
            eligible += 1
            new_edges = (edges - {e,f}) | {(u,12) for u in e+f}
            star, crossing = extensions_at(points, new_edges, e, f)
            if star:
                key = graph_key(sorted(new_edges))
                target = next(i for i, other in enumerate(targets) if equivalent(key, other))
                stars += 1
                star_classes.add(target)
                if crossing:
                    crossings += 1
                    crossing_classes.add(target)
    result = eligible, stars, len(star_classes), crossings, len(crossing_classes)
    assert result == (1002, 45, 17, 29, 13)
    print(f"{eligible} eligible edge pairs; {stars} extend at fixed positions "
          f"({len(star_classes)} classes); {crossings} extend at the old crossing "
          f"({len(crossing_classes)} classes).")


if __name__ == '__main__':
    audit(representatives())
