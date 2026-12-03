"""Regenerate the maximal graphs and check every coordinate certificate."""
import json
from pathlib import Path
from small_quartic_graphs import representatives as quartic
from maximal_deficient import representatives as deficient


def check(points, edges):
    assert len(set(map(tuple, points))) == len(points)
    for u, v in edges:
        x, y = points[u]
        dx, dy = points[v][0] - x, points[v][1] - y
        assert dx == 0 or dy in (0, dx, 2*dx, 3*dx)
        for w, (a, b) in enumerate(points):
            if w not in (u, v) and (a-x)*dy == (b-y)*dx:
                assert (a-x)*(a-x-dx) + (b-y)*(b-y-dy) > 0


def main():
    records = iter(Path(__file__).with_name('nine-points.jsonl').read_text().splitlines())
    checked = 0
    for generate, start in ((quartic, 5), (deficient, 1)):
        for n in range(start, 10):
            for graph in generate(n)[0]:
                if n == 5:
                    assert len(graph['edges']) == 10
                    continue
                points = json.loads(next(records))
                assert len(points) == n
                check(points, graph['edges'])
                checked += 1
    assert next(records, None) is None and checked == 149
    check([(0,0),(0,1),(-1,-1),(-1,-2),(-1,0)],
          [(i,j) for j in range(5) for i in range(j) if (i,j)!=(3,4)])
    print('Verified 149 rational-palette representatives and the punctured complete graph.')


if __name__ == '__main__':
    main()
