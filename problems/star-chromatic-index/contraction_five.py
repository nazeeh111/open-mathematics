"""Level-one contraction templates and a two-sheet obstruction, on named edges."""
from itertools import combinations, permutations, product
from collections import Counter

from pilot import accepts_constraints, direct_accepts, named_constraints

EDGES = list(combinations(range(5), 2))
PAIRS = []
for v in range(5):
    a, b, c, d = [i for i, e in enumerate(EDGES) if v in e]
    PAIRS.append([((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))])


def word(p):
    return tuple((p[i] + p[j]) % 5 for i, j in EDGES)


def canonical(w):
    labels = list(dict.fromkeys(w))
    return tuple(labels.index(c) for c in w)


WORDS = sorted({canonical(word(p)) for p in permutations(range(5))})


def split(sheets, switch=None):
    """Split each contracted vertex; switch one base edge cyclically through sheets."""
    ports = {}
    for layer, code in enumerate(sheets):
        for v, pairing in enumerate(code):
            for side, pair in enumerate(PAIRS[v][pairing]):
                for edge in pair:
                    ports[layer, v, edge] = layer * 10 + 2*v + side
    rim = []
    for layer in range(len(sheets)):
        for e, (a, b) in enumerate(EDGES):
            target = (layer+1) % len(sheets) if e == switch else layer
            rim.append((ports[layer, a, e], ports[target, b, e]))
    matching = [(v, v+1) for v in range(0, 10*len(sheets), 2)]
    return rim + matching



def windows(code):
    neighbors = [[] for _ in EDGES]
    for v, k in enumerate(code):
        for a, b in PAIRS[v][k]:
            neighbors[a].append(b)
            neighbors[b].append(a)
    checks = set()
    for a, ns in enumerate(neighbors):
        for b in ns:
            c, = [x for x in neighbors[b] if x != a]
            d, = [x for x in neighbors[c] if x != b]
            if len({a,b,c,d}) == 4:
                checks.add(min((a,b,c,d),(d,c,b,a)))
    return checks


def compatible(code):
    checks = windows(code)
    return [w for w in WORDS if all(w[a]!=w[c] or w[b]!=w[d] for a,b,c,d in checks)]


def all_proper_words():
    # In ten edges every one of five classes must be a matching of size two.
    matchings = {i: [set(pair) for pair in combinations(range(10), 2)
                     if len(set(EDGES[pair[0]] + EDGES[pair[1]])) == 4
                     and all(i not in EDGES[e] for e in pair)] for i in range(5)}
    for classes in product(*matchings.values()):
        if len(set.union(*classes)) == 10:
            yield canonical(tuple(next(c for c in range(5) if e in classes[c]) for e in range(10)))


if __name__ == "__main__":
    assert set(all_proper_words()) == set(WORDS)
    print(Counter(len(compatible(code)) for code in product(range(3), repeat=5)))

    # Sheet zero and sheet one use different local pairings at four vertices.
    sheets = [(0, 1, 2, 1, 0), (0, 2, 1, 0, 1)]
    edges = split(sheets, switch=0)
    constraints = named_constraints(edges)
    assert len(edges) == 30 and len(set(tuple(sorted(e)) for e in edges)) == 30
    neighbors = {u: set() for u in range(20)}
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    assert all(len(ns) == 3 for ns in neighbors.values())
    reached = {0}
    for _ in range(20):
        reached |= set.union(*(neighbors[u] for u in reached))
    assert len(reached) == 20
    assert all(not (neighbors[u] & neighbors[v]) for u, v in edges)
    assert all(len(neighbors[u] & neighbors[v]) <= 1 for u, v in combinations(range(20), 2))
    assert all(v in neighbors[u] for u,v in [(1,6),(6,5),(5,3),(3,8),(8,1)])
    for w in WORDS:
        colors = w*2 + (5,)*10
        assert not direct_accepts(edges, colors)
        assert not accepts_constraints(constraints, colors)
        witness = next((ac, bd) for ac, bd in constraints[1]
                       if colors[ac[0]] == colors[ac[1]] and colors[bd[0]] == colors[bd[1]])
        print(''.join(map(str, w)), witness)
    local = [compatible(s) for s in sheets]
    assert all(len(ws) == 1 for ws in local)
    colors = local[0][0] + local[1][0] + (5,)*10
    assert direct_accepts(edges, colors) and accepts_constraints(constraints, colors)
    print("six-color certificate", ''.join(map(str, colors)))
