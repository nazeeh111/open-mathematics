"""Local vacancy insertion into a prescribed six-color star edge coloring."""
from itertools import combinations, permutations, product
from pilot import direct_accepts, named_constraints, accepts_constraints, solve
from spare_surgery import edge_layers

COLORS = frozenset(range(6))
PAIRS = list(combinations(range(3), 2))
MAXIMAL = [(0, 1, 1, 2), (0, 0, 2, 2)]


def compatible(picks, flanks):
    return len(set(picks)) == 3 and all(
        picks[i] not in flanks[j] or picks[j] not in flanks[i] for i, j in PAIRS)


def make_site(flanks, weights):
    return tuple(flanks), tuple(zip(sorted(COLORS.difference(flanks)), weights))


def check_costs():
    for w in product(range(3), repeat=4):
        if 0 in w and sum(w) <= 4:
            assert any(all(x <= y for x, y in zip(sorted(w), v)) for v in MAXIMAL)
    sites = [make_site(a, w) for a in combinations(range(6), 2)
             for v in MAXIMAL for w in sorted(set(permutations(v)))]
    # Generate the entire exceptional orbit separately; no canonicalization
    # of the answer depends on the loop used to find failures.
    a = make_site((0, 1), (0, 1, 1, 2))
    b = make_site((2, 3), (0, 0, 2, 2))
    exception = set()
    for pi in permutations(range(6)):
        def rename(site):
            fs, ws = site
            return tuple(sorted(pi[c] for c in fs)), tuple(sorted((pi[c], n) for c, n in ws))
        exception.update(permutations(map(rename, (a, a, b))))
    failures = []
    for shape in MAXIMAL:
        first = make_site((0, 1), shape)
        count = 0
        for second, third in product(sites, repeat=2):
            triple = first, second, third
            feasible = any(i+j+k <= 2 and compatible((x, y, z), (first[0], second[0], third[0]))
                           for (x, i), (y, j), (z, k) in product(first[1], second[1], third[1]))
            assert (not feasible) == (triple in exception)
            count += not feasible
        failures.append(count)
    assert len(sites) == 270 and failures == [4, 4]
    return failures


def restore(edges, old, ports):
    """Construct a two-edit insertion. Vertices have integer names."""
    if len(ports) != 3 or len(set(ports)) != 3 or len(old) != len(edges):
        raise ValueError("Need three distinct ports and a color per edge")
    if not set(old) <= COLORS or not accepts_constraints(named_constraints(edges), old):
        raise ValueError("Invalid exterior coloring")
    if any(u == v for u, v in edges):
        raise ValueError("The exterior must be loopless")
    degrees = {}
    for edge in edges:
        for u in edge:
            degrees[u] = degrees.get(u, 0) + 1
    if any(d > 3 for d in degrees.values()) or any(degrees.get(u, 0)>2 for u in ports):
        raise ValueError("The joined graph must be subcubic")
    layers = [edge_layers(edges, port) for port in ports]
    for i, j in PAIRS:
        if any(ports[j] in edges[e] and d < 5 for e,d in layers[i].items()):
            raise ValueError("Two ports have distance below six")
    second = [[e for e,d in row.items() if d<=1] for row in layers]
    first = [[e for e,d in row.items() if d==0] for row in layers]
    moves = []
    for row, area in zip(layers, second):
        absent = COLORS - {old[e] for e,d in row.items() if d<=3}
        if not absent:
            raise ValueError("No vacancy through four edge levels")
        moves.extend((e,min(absent)) for e in area)
    center = 1 + max([*ports, *(v for edge in edges for v in edge)])
    joined = edges + [(u,center) for u in ports]
    tests = named_constraints(joined)
    for count in range(3):
        for changes in combinations(moves, count):
            trial = list(old)
            for e, color in changes:
                trial[e] = color
            flanks = [{trial[e] for e in area} for area in first]
            choices = [sorted(COLORS - {trial[e] for e in area}) for area in second]
            for spokes in product(*choices):
                word = trial + list(spokes)
                if compatible(spokes, flanks) and accepts_constraints(tests, word):
                    return joined, word
    raise AssertionError("Two-edit theorem failed")


def example():
    edges, colors, roots, levels = [], [], [], []
    next_vertex = 0
    for flanks, arms in [((0,1), ((3,5),(4,5)))] * 2 + [((2,3), ((4,5),(4,5)))]:
        root = next_vertex
        roots.append(root)
        next_vertex += 1
        local = {}
        for flank, pair in zip(flanks, arms):
            child = next_vertex
            next_vertex += 1
            local[flank] = len(edges)
            edges.append((root, child))
            colors.append(flank)
            for color in pair:
                end = next_vertex
                next_vertex += 2
                local[flank, color] = len(edges)
                edges.extend([(child, end), (end, end+1)])
                colors.extend([color, flank])
        levels.append(local)

    assert len(edges) == 30 and direct_accepts(edges, colors)
    joined = edges + [(u, next_vertex) for u in roots]
    tests = named_constraints(joined)
    for e in range(len(edges)):
        for new in COLORS:
            trial = colors.copy()
            trial[e] = new
            for spokes in permutations(range(6), 3):
                assert not accepts_constraints(tests, trial + list(spokes))
    solution = colors + [2,4,3]
    solution[levels[1][1,4]] = 2
    solution[levels[2][3]] = 0
    assert direct_accepts(joined, solution)
    computed, word = restore(edges, colors, roots)
    assert direct_accepts(computed, word)
    assert sum(c!=d for c,d in zip(colors,word)) == 2
    # Keep all three obstructions as subgraphs in one connected exterior
    # which actually needs six. Subdivide one edge of K4 and attach paths
    # to its degree-two vertex and three old tree leaves.
    core = [(40,42),(40,43),(41,42),(41,43),(42,43),(40,44),(44,41)]
    lower, nodes = solve(core, 5, 10000)
    assert lower is None and nodes == 6530
    edges += core
    colors += [0,1,1,2,3,4,5]
    for i, (u,v,names) in enumerate([(3,14,[1,0,4]), (16,25,[1,0,3]), (27,44,[1,0,1])]):
        a = 50+2*i
        edges.extend([(u,a),(a,a+1),(a+1,v)])
        colors.extend(names)
    assert direct_accepts(edges, colors)
    computed, word = restore(edges, colors, roots)
    assert direct_accepts(computed,word) and sum(c!=d for c,d in zip(colors,word)) == 2
    # Parallel IDs and an isolated port, with two limited-degree terminals.
    small = [(0,1),(0,1),(1,2),(2,3),(3,4),(4,5),(5,6)]
    computed, word = restore(small, [0,3,1,2,0,1,2], [0,6,99])
    assert direct_accepts(computed,word)
    return 30*6*120


if __name__ == '__main__':
    print('Exceptional cost rows for the two normalized sites:', check_costs())
    print('Zero/one-edit trials excluded; explicit two-edit coloring verified:', example())
