"""Check all ten-vertex triangle extensions of the nine-vertex catalogue."""
from itertools import permutations, product
from pathlib import Path
import json

from nine_vertices import check, deficient, quartic

DIRECTIONS = ((0, 1), (1, 0), (1, 1), (1, 2), (1, 3))


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def direct(points, edges, u, v):
    delta = tuple(points[v][i] - points[u][i] for i in (0, 1))
    for first, second in permutations(DIRECTIONS, 2):
        denominator = det(first, second)
        numerator = det(delta, second)
        scaled = [[denominator*x, denominator*y] for x, y in points]
        apex = [scaled[u][i] + numerator*first[i] for i in (0, 1)]
        try:
            check(scaled + [apex], edges)
        except AssertionError:
            continue
        return True
    return False


def main():
    directory = Path(__file__).parent
    old = iter((directory/'nine-points.jsonl').read_text().splitlines())
    extra = iter((directory/'ten-ear-points.jsonl').read_text().splitlines())
    total = replacements = 0
    for generate, start in ((quartic, 5), (deficient, 1)):
        for n in range(start, 10):
            for graph in generate(n)[0]:
                if n == 5:
                    continue
                points = json.loads(next(old))
                if n != 9:
                    continue
                edges = graph['edges']
                for u, v in edges:
                    choices = []
                    for endpoint in (u, v):
                        incident = [e for e in edges if endpoint in e and e != (u,v)]
                        choices.append(incident if len(incident) == 3 else [None])
                    for drop in product(*choices):
                        target = [e for e in edges if e not in drop] + [(u,n),(v,n)]
                        total += 1
                        if not direct(points, target, u, v):
                            drawing = json.loads(next(extra))
                            assert len(drawing) == 10
                            check(drawing, target)
                            replacements += 1
    assert next(extra, None) is None and (total, replacements) == (13809, 490)
    print(f'Checked {total} extensions, including {replacements} replacement drawings.')


if __name__ == '__main__':
    main()
