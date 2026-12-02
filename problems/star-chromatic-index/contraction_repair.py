"""Check prefix repairs and distances on the fixed paired K5 and its cyclic cover."""
from collections import Counter
from itertools import combinations, product

from contraction_five import EDGES, WORDS, compatible, split
from pilot import accepts_constraints, direct_accepts, named_constraints


def prefix_candidates(word):
    for a, b in combinations(range(5), 2):
        neighbors = [[] for _ in range(5)]
        for e, (u, v) in enumerate(EDGES):
            if word[e] in (a, b):
                neighbors[u].append((e, v))
                neighbors[v].append((e, u))
        for start in range(5):
            if len(neighbors[start]) != 1:
                continue
            u = start
            previous = None
            colors = list(word) + [5]*5
            for length in (1, 2):
                previous, u = next((e, v) for e, v in neighbors[u] if e != previous)
                colors[previous] = a + b - word[previous]
                result = colors.copy()
                result[10+u] = word[previous]
                yield length+1, result


def within_two(colors):
    yield colors
    for i in range(len(colors)):
        for c in range(6):
            if c == colors[i]:
                continue
            first = list(colors)
            first[i] = c
            yield first
            for j in range(i):
                for d in range(6):
                    if d != colors[j]:
                        second = first.copy()
                        second[j] = d
                        yield second


def fixed_base():
    word = WORDS[0]
    initial = word + (5,)*5
    candidates = [(0, initial), *prefix_candidates(word)]
    hist = Counter()
    sharp = None
    binary_failures = 0
    for p in product(range(3), repeat=5):
        graph = split([p])
        check = named_constraints(graph)
        distance, best = min(((d,c) for d,c in candidates if accepts_constraints(check,c)),
                             key=lambda entry: entry[0])
        assert direct_accepts(graph, best)
        if distance:
            for colors in binary_choices(graph, initial):
                assert not accepts_constraints(check, colors)
            binary_failures += 1
        if distance == 3:
            sharp = p
            assert all(not accepts_constraints(check,c) for c in within_two(initial))
        hist[distance] += 1
    assert binary_failures == 75 and hist == {0: 168, 2: 60, 3: 15}
    print('minimum changed edges by profile:', sorted(hist.items()), 'sharp profile:', sharp)
    # A single-edge change with M fixed cannot preserve properness on K5.
    classes = [set(frozenset(e for e,x in enumerate(w) if x == c) for c in range(5))
               for w in WORDS]
    assert all(len(s & t) == 1 for s,t in combinations(classes, 2))
    assert len(compatible((0,1,2,1,0))) == 1


def component(edges, colors, root, palette):
    ids = {i for i,c in enumerate(colors) if c in palette}
    found = [root]
    ids.remove(root)
    for e in found:
        new = {i for i in ids if set(edges[e]) & set(edges[i])}
        ids -= new
        found.extend(sorted(new))
    return set(found)


def binary_choices(graph, word):
    for a,b in combinations(range(6), 2):
        remaining = {i for i,c in enumerate(word) if c in (a,b)}
        pieces = []
        while remaining:
            part = component(graph,word,min(remaining),(a,b))
            pieces.append(part)
            remaining -= part
        for choices in product((False,True), repeat=len(pieces)):
            result = list(word)
            for flip, part in zip(choices, pieces):
                if flip:
                    for i in part:
                        result[i] = a+b-result[i]
            yield result


def cyclic_check(k):
    sheets = [(0,1,2,1,0),(0,2,1,0,1)]*k
    g = split(sheets, switch=0)
    n = len(sheets)
    h = [(u//2,v//2) for u,v in g[:10*n]]
    colors = list(WORDS[1])*n
    check = named_constraints(g)
    bad_windows = set(check[1])
    for l in range(n):
        local = (3,2,7,4) if l%2 == 0 else (2,5,4,8)
        a,b,c,d = (10*l+i for i in local)
        assert tuple(sorted((tuple(sorted((a,c))), tuple(sorted((b,d)))))) in bad_windows
        assert colors[a] == colors[c] and colors[b] == colors[d]
    for l in range(0,n,2):
        comp = component(h, colors, 10*l, (0,2))
        assert comp == {10*l+i for i in (0,2,9,14)}
        split_colors = colors + [5]*(5*n)
        for e in comp:
            assert component(g, split_colors, e, (0,2)) == {e}
            colors[e] = 2-colors[e]
    final = colors + [5]*(5*n)
    assert accepts_constraints(check, final)
    if k == 1:
        assert direct_accepts(g, final)
    print('layers', n, 'component moves', k, 'target verified')


if __name__ == '__main__':
    fixed_base()
    for pairs in (1,2,3):
        cyclic_check(pairs)
