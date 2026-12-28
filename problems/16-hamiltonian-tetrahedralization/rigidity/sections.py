"""Verify every possible quartet, up to symmetry, on an 18-site example."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from predicates import orient, sgn, supports, general, perturb

if not __debug__:
    raise SystemExit("enable assertions")

F = frozenset
V = set(range(18))
A = set(range(0, 16, 2))
B = set(range(1, 16, 2))
G = {16: A, 17: B}
for v in range(16):
    G[v] = {(v+j) % 16 for j in [-2, -1, 1, 2]} | {16 + v % 2}
TRI = [f for f in combinations(V, 3) if all(y in G[x] for x, y in combinations(f, 2))]


def eligible(ids):
    return not any(set(t) <= ids for t in TRI) and all(len(G[v] & ids) <= 2 for v in ids)


def symmetries():
    # Rotation by one exchanges the two caps. Reflection fixes the poles.
    rotation = [(i+1) % 16 for i in range(16)] + [17, 16]
    reflection = [(-i) % 16 for i in range(16)] + [16, 17]
    images = {tuple(range(18))}
    queue = list(images)
    for p in queue:
        assert {F(p[v] for v in t) for t in TRI} == set(map(F, TRI))
        for gen in [rotation, reflection]:
            q = tuple(gen[v] for v in p)
            if q not in images:
                queue.append(q)
                images.add(q)
    assert len(images) == 32
    return images


def verify(rows, pole, mark):
    assert len(rows) == 18 and rows[pole] == [0, 0, 0, 1] and pole in mark
    signs = supports(rows, TRI)
    assert {v for v in V if rows[v][0] == 0} == mark
    assert all(orient(rows, t) == 0 for t in combinations(mark, 4))
    if len(mark) == 5:
        return
    for i in (32, 64, 128, 256, 512, 1024, 2048):
        pair = [perturb(rows, pole, s, 2**i) for s in (-1, 1)]
        if sgn(orient(pair[0], mark)) * sgn(orient(pair[1], mark)) != -1:
            continue
        if any(any(orient(p, [*f, v])*s <= 0 for f, s in zip(TRI, signs)
                   for v in V-set(f)) for p in pair):
            continue
        if all(general(p) for p in pair):
            return
    raise AssertionError(("two general-position signs", mark))


def main():
    for cut in combinations(V, 4):
        left = V-set(cut)
        queue = [min(left)]
        for i in queue:
            queue.extend((G[i] & left) - set(queue))
        assert set(queue) == left
    permutations = symmetries()
    expected = {F(f) for f in combinations(V, 4) if eligible(F(f))}
    independent = {F(f) for f in combinations(V, 5) if all(not G[v] & set(f) for v in f)}
    seen = set()
    counts = Counter()
    records = json.loads(Path(__file__).with_name("sections.json").read_text())
    for entry in records:
        mark = F(entry["section"])
        assert len(mark) == len(entry["section"]) and mark in expected | independent
        orbit = {F(p[v] for v in mark) for p in permutations}
        assert not seen & orbit
        verify(entry["rows"], entry["origin"], mark)
        seen.update(orbit)
        count = sum(len(G[v] & mark) for v in mark)//2
        counts[len(mark), count] += len(orbit)
    assert seen == expected | independent
    print("boundary triangles, symmetry group", len(TRI), len(permutations))
    print("representatives, variable, fixed, independent fives",
          len(records), len(expected), 3060-len(expected), len(independent))
    print("sets by order and induced edges", sorted(counts.items()))


if __name__ == "__main__":
    main()
