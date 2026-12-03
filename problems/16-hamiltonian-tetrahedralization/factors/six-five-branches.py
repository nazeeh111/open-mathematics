"""Enumerate loop-free four-regular cell kernels on five branch vertices."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent
common = run_path(str(ROOT / "rank4-cell.py"))
VERTICES = range(5)
PAIRS = tuple(combinations(VERTICES, 2))
PERMS = tuple(permutations(VERTICES))


def four_regular():
    left = [4] * 5
    edges = []

    def fill(i):
        if i == len(PAIRS):
            if not any(left):
                yield tuple(edges)
            return
        a, b = PAIRS[i]
        for k in range(min(left[a], left[b]) + 1):
            if b == 4 and k != left[a]:
                continue
            left[a] -= k
            left[b] -= k
            edges.extend([(a, b)] * k)
            yield from fill(i + 1)
            if k:
                del edges[-k:]
            left[a] += k
            left[b] += k
    yield from fill(0)


def biconnected(edges):
    for omitted in VERTICES:
        remaining = set(VERTICES) - {omitted}
        queue = [min(remaining)]
        reached = set(queue)
        for a in queue:
            for u, v in edges:
                if a in (u, v):
                    for w in (u, v):
                        if w in remaining - reached:
                            reached.add(w)
                            queue.append(w)
        if reached != remaining:
            return False
    return True


def axis_families(edges):
    cycles = common["simple_cycles"](edges)
    def compatible(c, d):
        a, u = c
        b, v = d
        common_vertices = (u & v).bit_count()
        return ((not (a & b) and common_vertices <= 1)
                or ((a & b).bit_count() == 1 and common_vertices == 2))

    def choose(family, options, used, span):
        if len(family) == 6:
            if used == (1 << len(edges)) - 1:
                yield tuple(family)
            return
        for i, c in enumerate(options):
            if len(options) - i < 6 - len(family):
                break
            mask, _ = c
            if mask in span:
                continue
            next_options = [d for d in options[i+1:] if compatible(c, d)]
            yield from choose(family + [c], next_options, used | mask,
                              span | {s ^ mask for s in span})
    yield from choose([], cycles, 0, {0})


def patterns(edges, family):
    shared = 0
    for (a, _), (b, _) in combinations(family, 2):
        shared |= a & b
    for marked in range(1 << len(edges)):
        if marked & shared:
            continue
        directs = [e for i, e in enumerate(edges) if not (marked >> i & 1)]
        if len(set(directs)) != len(directs):
            continue
        if any(not (m & marked) and m.bit_count() < 3 for m, _ in family):
            continue
        yield tuple((a, b, (marked >> i)&1) for i, (a,b) in enumerate(edges))


def run():
    representatives = set()
    label_count = 0
    for edges in four_regular():
        label_count += 1
        if biconnected(edges):
            representatives.add(min(common["relabeled"](edges,p) for p in PERMS))
    counts = Counter()
    residuals = {}
    for edges in sorted(representatives):
        autom = [p for p in PERMS if common["relabeled"](edges,p) == edges]
        @lru_cache(None)
        def canonical(rows):
            return min(tuple(sorted((*sorted((p[a],p[b])),r) for a,b,r in rows))
                       for p in autom)
        for family in axis_families(edges):
            counts["families"] += 1
            for rows in patterns(edges, family):
                key = canonical(rows)
                if key not in residuals:
                    residuals[key] = not common["has_path"](5,key)
    assert (label_count, len(representatives), counts["families"], len(residuals)) == (158, 5, 205, 26)
    print("labeled graphs",label_count,"two-connected types",len(representatives),
          "axis families",counts["families"],"marked kernels",len(residuals))
    failures = [k for k, bad in sorted(residuals.items()) if bad]
    for i, k in enumerate(failures, 1):
        print("untraceable",i,k)
    return failures


def antistar(lengths, apex):
    """Two rows over each run. The apex deletes exactly its own triangle row."""
    result = []
    fresh = 8
    for (a, b), length in zip(combinations(range(4), 2), lengths):
        i, j = sorted(set(range(4)) - {a, b})
        rim = [4+i, *range(fresh, fresh+length-1), 4+j]
        fresh += length-1
        for u,v in zip(rim, rim[1:]):
            for pole in (a, b):
                if pole != apex:
                    result.append(frozenset((pole, u, v)))
    assert len(result) == len(set(result))
    return result


def triangle_path(triangles):
    n = len(triangles)
    adj = [tuple(j for j,u in enumerate(triangles) if len(t & u) == 2)
           for t in triangles]
    @lru_cache(None)
    def extend(i, left):
        if left == 0:
            return (i,)
        for j in adj[i]:
            if left >> j & 1:
                suffix = extend(j, left ^ (1 << j))
                if suffix is not None:
                    return (i, *suffix)
        return None
    for i in range(n):
        path = extend(i, ((1 << n)-1) ^ (1 << i))
        if path is not None:
            assert len(path) == n and set(path) == set(range(n))
            assert all(len(triangles[a] & triangles[b]) == 2 for a,b in zip(path, path[1:]))
            return path
    return None


def finish(failures):
    assert len(failures) == 2
    for k, count in zip(failures, (5,6)):
        edges = tuple((a,b) for a,b,_ in k)
        assert edges == PAIRS
        assert [r for _,_,r in k] == [0]*(10-count) + [1]*count
        families = [f for f in axis_families(edges) if any(row == k for row in patterns(edges,f))]
        assert len(families) == 1
        assert all(m.bit_count() == 3 and nodes & 1 for m,nodes in families[0])
    histogram = Counter()
    for lengths in product((1,2), repeat=6):
        successes = sum(triangle_path(antistar(lengths, apex)) is not None for apex in range(4))
        assert successes
        histogram[successes] += 1
    assert histogram == {4: 64}
    print("possible central apices per parity vector", dict(sorted(histogram.items())))


if __name__ == "__main__":
    finish(run())
