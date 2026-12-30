"""Finite verification for Choosing contacts for Hamiltonian tetrahedralizations.

Only the Python standard library is required. The sign table is read directly
from the companion paper. Its coverage and all its requests are checked here.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O. This verifier uses assertions.")

X, Y, P = 6, 7, 8
SITES = tuple(range(8))
CORNERS = tuple(range(6))
TARGET = ((X, Y, 0), (Y, X, 3),
          (X, 0, 1), (X, 1, 2), (X, 2, 3),
          (Y, 3, 4), (Y, 4, 5), (Y, 5, 0))
TRIPLES = list(combinations(SITES, 3))


def cyclic(seq):
    return zip(seq, seq[1:] + seq[:1])


def signed_index(t):
    """The signed variable number of the assertion that t turns left."""
    parity = sum(i > j for i, j in combinations(t, 2)) % 2
    return (-1)**parity * (TRIPLES.index(tuple(sorted(t))) + 1)


def read_table():
    """Read the certificate printed in the paper, with no duplicate data file."""
    tex = Path(__file__).resolve().parents[1] / "face-choices.tex"
    source = tex.read_text(encoding="utf-8")
    block = source.split("% BEGIN SIGN ROWS\n")[1].split("% END SIGN ROWS")[0]
    rows, tests = [], []
    for line in block.splitlines():
        assert line.endswith(r"\\")
        number, plus, minus, request = [t.strip().strip("$") for t in line[:-2].split("&")]
        assert int(number) == len(rows)+1
        signs = []
        for sign, column in ((1, plus), (-1, minus)):
            for word in column.split(","):
                triple = tuple(map(int, word))
                assert triple in TRIPLES
                signs.append(sign * signed_index(triple))
        assert len(signs) == len(set(map(abs, signs)))
        rows.append(frozenset(signs))
        demands = []
        for entry in request.split(","):
            if entry.startswith(r"\overline{") and entry.endswith("}"):
                word, bit = entry[len(r"\overline{"):-1], 0
            else:
                word, bit = entry, 1
            a, b = map(int, word)
            assert a in CORNERS and b in CORNERS and a != b
            demands.append((a, b, bit))
        if len(demands) == 3:
            sides = {(a, b) for a, b, _ in demands}
            assert len(sides) == 3 and sides <= set(cyclic(CORNERS))
        else:
            (a, c, _), (b, d, _) = demands
            assert a < b < c < d and max(b-a, c-b, d-c, a+6-d) <= 2
        tests.append(demands)
    assert len(set(rows)) == len(rows)
    return rows, tests


def transforms(rows):
    """Identity, half-turn, reflection i -> 3-i, and their composition."""
    def rotate(v, halfturn, reflect):
        def image(i):
            if i in (X, Y):
                return 13-i if halfturn else i
            a = (3-i if reflect else i)
            return (a + (3 if halfturn else 0)) % 6
        t = tuple(image(i) for i in TRIPLES[abs(v)-1])
        sign = -1 if (v < 0) != reflect else 1
        return sign * signed_index(t)

    out = []
    for halfturn, reflect in product((False, True), repeat=2):
        for row in rows:
            shifted = frozenset(rotate(v, halfturn, reflect) for v in row)
            if shifted not in out:
                out.append(shifted)
    return out


def geometry_clauses():
    """Every generic projection satisfies every disjunction produced here."""
    def v(a, b, c):
        return signed_index((a, b, c))

    edges = set()
    for a, b, c in TARGET:
        yield (v(a, b, c),)
        edges.update(tuple(sorted(e)) for e in cyclic((a, b, c)))
        for h in set(SITES) - {a, b, c}:
            # No other projected site lies in a target triangle.
            yield (-v(a, b, h), -v(b, c, h), -v(c, a, h))
    for (i, j), (a, b) in combinations(sorted(edges), 2):
        if len({i, j, a, b}) == 4:
            # The signs across the two supporting lines cannot both be opposite.
            for s, t in product((-1, 1), repeat=2):
                yield (s*v(i, j, a), -s*v(i, j, b),
                       t*v(a, b, i), -t*v(a, b, j))

    for a, b, c, d in combinations(SITES, 4):
        for s in (-1, 1):
            # Cofactors in the affine dependence sum to zero.
            yield (s*v(a, b, c), -s*v(a, b, d), s*v(a, c, d), -s*v(b, c, d))
        for u in set(SITES) - {a, b, c, d}:
            # The three terms of the planar Pluecker identity sum to zero.
            terms = ((v(u, a, b), v(u, c, d)), (-v(u, a, c), v(u, b, d)),
                     (v(u, a, d), v(u, b, c)))
            # Forbid every assignment making all products have the same sign.
            for s in (-1, 1):
                for signs in product((-1, 1), repeat=3):
                    yield tuple(literal for e, (x, y) in zip(signs, terms)
                                for literal in (e*x, s*e*y))


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def prove_cover(regions):
    """Exhaust the cases evading all the listed sufficient conditions.

    A clause with every literal false under a partial assignment rejects that
    branch. If exactly one unassigned literal is left, it must be true.
    """
    constraints = list(geometry_clauses())
    constraints.extend(tuple(-v for v in row) for row in regions)
    watch = [[] for _ in TRIPLES]
    for row in constraints:
        scope = sum(1 << (abs(v)-1) for v in row)
        assert scope.bit_count() == len(row)
        bad = sum(1 << (abs(v)-1) for v in row if v < 0)
        for i in bits(scope):
            watch[i].append((scope, bad))

    order = sorted(range(len(TRIPLES)), key=lambda i: -len(watch[i]))
    all_set = (1 << len(TRIPLES)) - 1
    nodes = 0

    def visit(fixed, positive, todo):
        nonlocal nodes
        nodes += 1
        while todo:
            i = (todo & -todo).bit_length()-1
            todo ^= 1 << i
            for scope, bad in watch[i]:
                if fixed & scope & (positive ^ bad):
                    continue
                free = scope & ~fixed
                if not free:
                    return
                if not free & (free-1):
                    fixed |= free
                    positive |= free & ~bad
                    todo |= free
        assert fixed != all_set, f"uncovered assignment {positive}"
        i = next(i for i in order if not fixed & (1 << i))
        bit = 1 << i
        visit(fixed | bit, positive, bit)
        visit(fixed | bit, positive | bit, bit)

    visit(0, 0, all_set)
    return nodes


def cell(*labels):
    return frozenset(labels)


def one_step(mesh, allowed):
    """Generate only the two positive geometric operations in the paper."""
    link = [tuple(sorted(t - {P})) for t in mesh if P in t]
    left = {}
    for a, b, c in link:
        if signed_index((a, b, c)) not in allowed:
            b, c = c, b
        assert signed_index((a, b, c)) in allowed
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            assert (i, j) not in left
            left[i, j] = k

    # List the true edges of the original patch explicitly.
    spokes = [(X, i) for i in (0, 1, 2, 3)]
    spokes += [(Y, i) for i in (3, 4, 5, 0)] + [(X, Y)]
    for a, b in spokes:
        if (a, b) not in left or (b, a) not in left:
            continue
        c, d = left[a, b], left[b, a]
        if not {signed_index((a, d, c)), signed_index((b, c, d))} <= allowed:
            continue
        if any({c, d} <= t for t in mesh):
            continue
        old = {cell(P, a, b, c), cell(P, a, b, d)}
        assert old <= mesh
        new = {cell(P, a, c, d), cell(P, b, c, d), cell(a, b, c, d)}
        yield (mesh - old) | new

    for z in (X, Y):
        old = {t for t in mesh if {P, z} <= t}
        if len(old) != 3:
            continue
        rim = set.union(*(set(t) - {P, z} for t in old))
        assert len(rim) == 3
        a = min(rim)
        b = next(i for i in rim if i != a and (a, i) in left
                 and left[a, i] == z)
        c, = rim - {a, b}
        assert left[b, c] == left[c, a] == z
        if signed_index((a, b, c)) not in allowed:
            continue
        if any(rim <= t for t in mesh):
            continue
        yield (mesh - old) | {cell(P, a, b, c), cell(z, a, b, c)}


def fillings(row, depth):
    allowed = row | set(map(signed_index, TARGET))
    source = frozenset(cell(P, *t) for t in TARGET)
    reached = {source}
    latest = {source}
    yield source
    for _ in range(depth):
        latest = {nxt for mesh in latest for nxt in one_step(mesh, allowed)} - reached
        if not latest:
            return
        reached.update(latest)
        yield from latest


@cache
def pairings(ports):
    """All perfect matchings, including crossings."""
    if not ports:
        return (frozenset(),)
    result = []
    a = ports[0]
    for j, b in enumerate(ports[1:], 1):
        for rest in pairings(ports[1:j] + ports[j+1:]):
            result.append(rest | {(a, b)})
    return tuple(result)


def joins(a, b):
    """Test for a single alternating circuit by actual connectivity."""
    vertices = set().union(*a)
    assert vertices == set().union(*b)
    seen = {min(vertices)}
    while True:
        nxt = seen.union(*(e for e in a | b if seen.intersection(e)))
        if seen == nxt:
            return seen == vertices
        seen = nxt


def geometry_graph(mesh, n, pole):
    cells = tuple(sorted(mesh, key=lambda t: tuple(sorted(t))))
    adj = [tuple(j for j, t in enumerate(cells) if len(t & u) == 3)
           for u in cells]
    owners = []
    for i in range(n):
        face = {pole, i, (i+1) % n}
        owner, = [j for j, t in enumerate(cells) if face <= t]
        owners.append(owner)
    return cells, adj, owners


def find_paths(graph, pairing):
    """Partition into spanning visits by extending one path at a time."""
    cells, adj, owners = graph
    pairs = tuple(sorted(pairing))
    full = frozenset(range(len(cells)))

    def search(remaining, i, partial):
        if i == len(pairs):
            return () if not remaining else None
        a, b = pairs[i]
        v = partial[-1] if partial else owners[a]
        if v not in remaining:
            return None
        current = partial + (v,) if not partial else partial
        remaining = remaining - {v}
        if v == owners[b]:
            rest = search(remaining, i+1, ())
            if rest is not None:
                return (current,) + rest
            return None
        if owners[b] not in remaining:
            return None
        reserved = {owners[j] for p in pairs[i+1:] for j in p}
        for nxt in adj[v]:
            if nxt in remaining and nxt not in reserved:
                answer = search(remaining, i, current+(nxt,))
                if answer is not None:
                    return answer
        return None

    answer = search(full, 0, ())
    if answer is not None:
        # Check the returned order from the cells themselves.
        assert len(answer) == len(pairs)
        assert sorted(v for part in answer for v in part) == list(range(len(cells)))
        for part, (a, b) in zip(answer, pairs):
            assert part[0] == owners[a] and part[-1] == owners[b]
            for u, v in zip(part, part[1:]):
                assert len(cells[u] & cells[v]) == 3
    return answer


def selections(n):
    return tuple(ports for k in range(2, n+1, 2)
                 for ports in combinations(range(n), k))


@cache
def feasible(mesh, n=6, pole=P):
    graph = geometry_graph(mesh, n, pole)
    return frozenset(a for ports in selections(n) for a in pairings(ports)
                     if find_paths(graph, a) is not None)


def unsafe(available, n):
    return [ports for ports in selections(n)
            if any(not any(a in available and joins(a, b) for a in pairings(ports))
                   for b in pairings(ports))]


def parity(s, pair):
    a, b = sorted(pair)
    return sum(a <= i < b for i in s) % 2


def find_request(bad, n):
    sides = tuple(cyclic(tuple(range(n))))
    for triple in combinations(sides, 3):
        if all(len({parity(s, ab) for s in bad}) <= 1 for ab in triple):
            return "A", triple
    for a, b, c, d in combinations(range(n), 4):
        if max(b-a, c-b, d-c, a+n-d) > 2:
            continue
        crossing = ((a, c), (b, d))
        if all(len({parity(s, ab) for s in bad}) <= 1 for ab in crossing):
            return "B", crossing
    return None


def check_request(available, n):
    bad = unsafe(available, n)
    request = find_request(bad, n)
    assert request is not None, bad
    kind, alternatives = request
    # Negate the common values and test the disjunction on all nonconstant
    # binary vertex colorings, checking the stated quantifiers once more.
    demands = tuple((a, b, 1-parity(bad[0], (a, b)) if bad else 0)
                    for a, b in alternatives)
    verify_demands(available, n, demands)
    return kind, len(bad)


def verify_demands(available, n, demands):
    for color in product((0, 1), repeat=n):
        active = tuple(i for i in range(n) if color[i] != color[(i+1) % n])
        if not active or not any(color[a] ^ color[b] == bit for a, b, bit in demands):
            continue
        for outside in pairings(active):
            assert any(inside in available and joins(inside, outside)
                       for inside in pairings(active))


def check_split_hexagons():
    rows, tests = read_table()
    assert len(rows) == 29
    rows = transforms(rows)
    assert len(rows) == 104
    ignored = set(TRIPLES) - {TRIPLES[abs(i)-1] for row in rows for i in row}
    ignored -= {tuple(sorted(t)) for t in TARGET}
    assert ignored == {(0, 2, 4), (1, 3, 5)}
    assert (min(map(len, rows)), max(map(len, rows))) == (6, 12)
    nodes = prove_cover(rows)
    assert nodes == 1145
    print(f"Sign cover: {len(rows)} regions, {nodes} search nodes.", flush=True)
    counts = Counter()
    total = 0
    worst = 0
    for i, row in enumerate(rows, 1):
        meshes = list(fillings(row, 5))
        total += len(meshes)
        available = set().union(*(feasible(mesh) for mesh in meshes))
        kind, n = check_request(available, 6)
        if i <= len(tests):
            verify_demands(available, 6, tests[i-1])
        if i == 2:
            bad = unsafe(available, 6)
            assert len(meshes) == 5
            assert bad == [(0, 2), (1, 5), (1, 2, 3, 4), (1, 2, 3, 5)]
            assert all(parity(s, (0, 2)) == parity(s, (1, 4)) == 1 for s in bad)
        counts[kind] += 1
        worst = max(worst, n)
    assert (total, feasible.cache_info().currsize, worst) == (974, 298, 5)
    assert counts == Counter(A=88, B=16)
    print(f"Split hexagons: {total} mesh visits, {feasible.cache_info().currsize} distinct meshes.")
    print(f"Requests: {counts['A']} side triples, {counts['B']} crossing pairs.")
    print(f"Largest number of unsafe nonempty contact sets: {worst}.", flush=True)


@cache
def triangulations(a, b):
    if b == a+1:
        return ((),)
    return tuple(left + right + ((a, i, b),) for i in range(a+1, b)
                 for left in triangulations(a, i) for right in triangulations(i, b))


def symmetry_class(n, ports):
    return min(tuple(sorted((s*i+r) % n for i in ports))
               for r in range(n) for s in (-1, 1))


def check_prisms():
    """All exterior matchings for each class of port sets up to dihedral order."""
    for n in range(5, 10):
        needed = sorted({symmetry_class(n, s) for s in selections(n) if len(s) <= n-2})
        cases = all_paths = 0
        meshes = [frozenset(cell(p, *triangle) for p in (n, n+1) for triangle in tri)
                  for tri in triangulations(0, n-1)]
        graphs = [geometry_graph(mesh, n, n+1) for mesh in meshes]
        for ports in needed:
            uncovered = set(pairings(ports))
            cases += len(uncovered)
            for graph in graphs:
                if not uncovered:
                    break
                for inside in pairings(ports):
                    good = [a for a in uncovered if joins(a, inside)]
                    if good and find_paths(graph, inside) is not None:
                        uncovered.difference_update(good)
                        all_paths += 1
            assert not uncovered, (n, ports, uncovered)
        assert (len(needed), cases) == {5: (2, 2), 6: (6, 12), 7: (7, 15),
                                        8: (16, 88), 9: (21, 139)}[n]
        print(f"{n}-gons: {len(needed)} contact sets, {cases} exterior matchings, "
              f"{all_paths} checked path partitions.", flush=True)


if __name__ == '__main__':
    check_split_hexagons()
    check_prisms()
