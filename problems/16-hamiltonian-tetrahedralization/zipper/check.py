"""Exact tests on the ordered rooted pairs and additional larger examples."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from zipper import Pair, sides


def instances(n):
    for b, c in combinations(range(1, n), 2):
        chains = [set(range(b+1)), set(range(b, c+1)), set(range(c, n)) | {0}]

        @lru_cache(None)
        def polygons(i, j, outside):
            if j == i+1:
                return [()]
            if outside and (i, j) != (0, n-1) and any({i,j} <= s for s in chains):
                return []
            return [((i, k, j % n),) + p + q
                    for k in range(i+1, j)
                    for p in polygons(i, k, outside)
                    for q in polygons(k, j, outside)]

        outer = polygons(0, n-1, True)
        if not outer:
            continue
        for p, q, r in product(polygons(0, b, False), polygons(b, c, False),
                               polygons(c, n, False)):
            X = ((0, b, c),) + p + q + r
            edges = set().union(*(sides(t) for t in X))
            low = {i for i in range(n) if i not in X[0]
                   and sum(i in e for e in edges) == 2}
            for Y in outer:
                if all(sum(i in t for t in Y) >= 3 for i in low):
                    yield X, Y


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    counts = Counter()
    for n in range(4, 11):
        trees = Counter()
        for X, Y in instances(n):
            pair = Pair(X, Y)
            trees[len(pair.ends)] += 1
            for singleton in X[0]:
                _, kind, _ = pair.solve(singleton)
                counts[kind] += 1
        print(n, trees[2], trees[3], 3*sum(trees.values()), flush=True)
    print('By decision', dict(sorted(counts.items())))
    import json
    from pathlib import Path

    examples = json.loads(Path(__file__).with_name('arms.json').read_text())
    assert set(examples) == {''.join(z) for z in product("UW", "UV", "WV")}
    for key, (singleton, X, Y) in examples.items():
        pair = Pair(X, Y)
        assert singleton in pair.root
        for s in X[0]:
            _, case, _ = pair.solve(s)
            if s == singleton:
                assert case == key
    print('All eight pivot choices verified.')

    example = json.loads(Path(__file__).with_name('example24.json').read_text())
    pair = Pair(example['X'], example['Y'])
    expected = {0: [4, 9, 18, 23, 28], 12: [1, 18, 40], 20: [1, 4, 9, 28, 31]}
    assert pair.root == (0, 12, 20) and pair.ends == [0, 12]
    assert [example['sites'][i] for i in pair.root] == [2, 4, 8]
    assert sorted(example['triangles']) == list(range(44))
    assert sorted(example['sites']) == list(range(24))
    for s in pair.root:
        colors, case, cycle = pair.solve(s)
        missed = sorted(example['triangles'][j] for j in range(44) if j not in cycle)
        assert case == 'path' and missed == expected[s]
        if s == 20:
            assert sorted(i for i in colors if colors[i]) == [
                1, 2, 3, 5, 9, 10, 13, 14, 17, 18, 20, 22, 23]
        print('24 sites, singleton', s, 'length', len(cycle), 'omissions', missed)
