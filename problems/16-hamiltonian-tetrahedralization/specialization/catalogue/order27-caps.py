"""Audit triangular host contacts of one-polygon prime chambers, from plantri -pc3m3a."""
from collections import Counter
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path
import sys

BASE = Path(__file__).resolve().parents[2]
boundary_signatures = run_path(str(BASE / 'gluing/cap-census.py'))['boundary_signatures']
EXPECTED = {
    5: (2, 1, 4), 6: (7, 2, 11), 7: (34, 4, 29),
    8: (257, 13, 119), 9: (2606, 41, 454), 10: (32300, 162, 2106),
    11: (440564, 698, 10436),
}


def faces_from_rotation(rotation):
    seen = set()
    faces = []
    for u, neighbors in enumerate(rotation):
        for v in neighbors:
            if (u, v) in seen:
                continue
            x, y = u, v
            face = []
            while (x, y) not in seen:
                face.append(x)
                seen.add((x, y))
                row = rotation[y]
                x, y = y, row[(row.index(x) + 1) % len(row)]
            if (x, y) != (u, v) or len(set(face)) != len(face):
                raise ValueError("invalid face cycle")
            faces.append(face)
    return faces


def audit(rotation):
    faces = faces_from_rotation(rotation)
    larger = [face for face in faces if len(face) > 3]
    if len(larger) != 1:
        return 0
    triangles = [sum(1 << v for v in face) for face in faces if len(face) == 3]
    triangle_set = set(triangles)
    for a, neighbors in enumerate(rotation):
        for b, c in combinations(neighbors, 2):
            if a < b and a < c and b in rotation[c]:
                if (1 << a | 1 << b | 1 << c) not in triangle_set:
                    return 0

    missing = [{1 << v for v in range(len(rotation)) if f >> v & 1} for f in triangles]
    rim = larger[0]
    for i in range(len(rim)):
        r = rim[i:] + rim[:i]
        fan = [1 << r[0] | 1 << a | 1 << b for a, b in pairwise(r[1:])]
        witnessed = boundary_signatures(triangles + fan)
        for needed, pairs in zip(missing, witnessed):
            needed.difference_update(pairs)
        if not any(missing):
            return len(triangles)
    raise ValueError(f"uncovered contact pairs {missing} in {rotation}")


def main(order):
    counts = Counter()
    for line in sys.stdin:
        n, embedding = line.split()
        rotation = [[ord(c)-ord('a') for c in row] for row in embedding.split(',')]
        if len(rotation) != int(n) or int(n) != order:
            raise ValueError("wrong record order")
        counts['graphs'] += 1
        ports = audit(rotation)
        if ports:
            counts['pieces'] += 1
            counts['ports'] += ports
    result = counts['graphs'], counts['pieces'], counts['ports']
    if result != EXPECTED[order]:
        raise ValueError(f"unexpected census totals {result}")
    print(order, *result)


if __name__ == '__main__':
    main(int(sys.argv[1]))
