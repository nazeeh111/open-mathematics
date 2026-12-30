"""Optional count of all optimal meshes on the left interval, including its closed end."""

from collections import Counter
from itertools import combinations
from pathlib import Path
from sys import argv

from old_loss import F, Q, det, flip, p, replacements, sphere, turns

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

POINTS = Q + ((1000, 1874, 1),)
WALL = (7, 12, 15, p)


def volume(t):
    return det(POINTS, t)


def boundary(cells):
    """Coefficients of the oriented triangular boundary of positively oriented cells."""
    result = Counter()
    for t in cells:
        sign = 1 if volume(t) > 0 else -1
        for i in range(4):
            result[t[:i] + t[i + 1 :]] += sign
            sign = -sign
    return {f: m for f, m in result.items() if m}


def fillings(C, old):
    vertices = sorted(set().union(*C))
    pool = [t for t in combinations(vertices, 4) if t not in old]
    faces = {t: boundary([t]) for t in pool}
    by_side = {}
    for t in pool:
        for side in faces[t].items():
            by_side.setdefault(side, []).append(t)

    def extend(required, closed, cells):
        if not required:
            yield tuple(sorted(cells))
            return
        side = next(iter(required.items()))
        for t in by_side.get(side, []):
            extra = faces[t]
            if not closed.isdisjoint(extra):
                continue
            if any(required[f] != s for f, s in extra.items() if f in required):
                continue
            todo, done = required.copy(), closed.copy()
            for f, s in extra.items():
                if f in todo:
                    del todo[f]
                    done.add(f)
                else:
                    todo[f] = -s
            yield from extend(todo, done, cells + (t,))

    yield from extend(boundary(C), set(), ())


def constructive(C, target):
    """Certify a realization by 2-to-3 flips avoiding the coplanar quadruple."""
    if len(C) == len(target):
        return set(C) == set(target)
    if len(C) > len(target):
        return False
    for a, b in combinations(C, 2):
        if len(set(a) & set(b)) != 3:
            continue
        u, v, w = sorted(set(a) & set(b))
        (x,) = set(a) - set(b)
        (y,) = set(b) - set(a)
        signs = [volume((x, y, j, k)) for j, k in ((u, v), (v, w), (w, u))]
        if min(signs) <= 0 <= max(signs):
            continue
        after = flip(C, a, b, volume)
        if WALL not in after and constructive(after, target):
            return True
    return False


def count(T):
    cone = tuple(t + (p,) for i, t in enumerate(T) if i != F)
    marks = tuple(e + (p,) for e in combinations(T[F], 2))
    neighbors = {t: [u for u in cone if len(set(t) & set(u)) == 3] for t in cone}
    pairs = {tuple(sorted((a, b))) for a in cone for b in neighbors[a]}
    triples = {
        tuple(sorted((a, b, c))) for a in cone for b, c in combinations(neighbors[a], 2)
    }
    connected = {
        tuple(sorted(C + (u,)))
        for C in triples
        for t in C
        for u in neighbors[t]
        if u not in C
    }
    assert len(connected) == 296
    split = {}
    for a, b in combinations(pairs, 2):
        C = tuple(sorted(a + b))
        if len(set(C)) == 4 and C not in connected:
            assert C not in split
            split[C] = a, b
    assert len(split) == 1955
    tested = Counter()
    successful = Counter()

    def inspect(kind, C, R):
        assert boundary(C) == boundary(R)
        outside = tuple(t for t in cone if t not in C)
        k = turns(outside + R, marks)
        tested[kind, k] += 1
        if k == 3:
            assert constructive(C, R)
            successful[kind, len(R)] += 1

    for C in sorted(connected):
        for R in set(fillings(C, cone)):
            inspect("connected", C, R)
    print("Connected", sorted(tested.items()), sorted(successful.items()), flush=True)
    assert [tested["connected", k] for k in range(4)] == [12, 48, 124, 12]
    assert [successful["connected", m] for m in range(6, 11)] == [1, 3, 4, 3, 1]
    options = {a: list(replacements(a, cone, volume)) for a in pairs}
    for C, (a, b) in sorted(split.items()):
        for U in options[a]:
            for V in options[b]:
                inspect("split", C, U + V)
    print("All", sorted(tested.items()), sorted(successful.items()), flush=True)
    assert [tested["split", k] for k in range(4)] == [11, 53, 278, 330]
    assert successful["split", 6] == 330 and sum(successful.values()) == 342


if __name__ == "__main__":
    if len(argv) != 2:
        raise SystemExit("Run python3 count_minima.py path/to/ladders/catalogue.txt")
    count(sphere(Path(argv[1]).read_text(encoding="ascii").splitlines()))
