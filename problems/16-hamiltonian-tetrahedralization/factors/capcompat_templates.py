"""Emit rank-three templates, identifying only explicit marked-complex isomorphisms."""
from collections import defaultdict
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

library = run_path(str(Path(__file__).with_name('cap-three.py')))
extract = library['extract']


def with_axes(cells, joins):
    shape = extract(cells, joins)
    if shape is None:
        return None
    faces, strips = shape
    def edges(simplices):
        return {edge for simplex in simplices for edge in combinations(sorted(simplex), 2)}

    axes = sorted(edges(cells) - edges(faces))
    assert len(axes) == 3
    return faces, strips, axes


def normalize(faces, strips, axes):
    incidence = defaultdict(list)
    for triangle in faces:
        for a, b, c in permutations(triangle):
            incidence[a, b].append(c)
    best = None
    for triangle in faces:
        for start in permutations(triangle):
            labels = {v: j for j, v in enumerate(start)}
            seen = {tuple(sorted(start))}
            queue = [start]
            for a, b, c in queue:
                for x, y, old in ((a,b,c), (b,c,a), (c,a,b)):
                    z, = (v for v in incidence[x,y] if v != old)
                    face = tuple(sorted((x, y, z)))
                    if face not in seen:
                        labels.setdefault(z, len(labels))
                        seen.add(face)
                        queue.append((x,y,z))
            def mapped(row):
                return tuple(sorted(labels[v] for v in row))

            candidate = (tuple(sorted(mapped(f) for f in faces)),
                         tuple(sorted((labels[c], *mapped((p,q)), *mapped((x,y)))
                                      for c,p,q,x,y in strips)),
                         tuple(sorted(mapped(e) for e in axes)))
            if best is None or candidate < best:
                best = candidate
    return best


if __name__ == '__main__':
    generate = library['gen']
    generate.__globals__['extract'] = with_axes
    shapes = generate()
    assert len(shapes) == 368
    for faces, strips, axes in sorted({normalize(*s) for s in shapes}):
        print(len(faces), len(strips), *(v for row in (*faces, *strips, *axes) for v in row))
