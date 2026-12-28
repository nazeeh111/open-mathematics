"""
Exhaustive distances for the small examples. Run python3 -B check_small.py.
Only the input coordinate and height generator is shared with verify.py.
"""
from functools import cache
from itertools import combinations, product

from verify import coordinates


def det(rows):
    """Fraction-free elimination, independent of the four-row formula."""
    a = [list(row) for row in rows]
    n = len(a)
    sign, previous = 1, 1
    for j in range(n-1):
        if not a[j][j]:
            for i in range(j+1, n):
                if a[i][j]:
                    a[i], a[j] = a[j], a[i]
                    sign *= -1
                    break
            else:
                return 0
        pivot = a[j][j]
        for i in range(j+1, n):
            for k in range(j+1, n):
                a[i][k] = (a[i][k]*pivot - a[i][j]*a[j][k]) // previous
        previous = pivot
    return sign * a[-1][-1]


def bits(mask):
    while mask:
        low = mask & -mask
        yield low
        mask -= low


def check(k, circle):
    rows, heights = coordinates(k, circle)
    n = len(rows)
    vertices = range(n)
    lifted = [tuple(row)+(h,) for row, h in zip(rows, heights)]
    labels = list(combinations(vertices, 4))
    cells = {t: 1 << i for i, t in enumerate(labels)}
    neighbors = {bit: 0 for bit in cells.values()}
    minors = {t: det(rows[j] for j in t) for t in labels}
    assert all(minors.values())
    forced = (1 << len(labels)) - 1
    moves = {}
    # Each circuit gives two possible triangulations of its convex hull.
    # The sign of its lifted determinant also tests each lower face.
    for support in combinations(vertices, 5):
        lift = det(lifted[i] for i in support)
        local = []
        positive, negative = 0, 0
        for i in range(5):
            t = support[:i]+support[i+1:]
            coeff = (-1)**i * minors[t]
            bit = cells[t]
            local.append(bit)
            if coeff*lift <= 0:
                forced &= ~bit
            if coeff > 0:
                positive |= bit
            else:
                negative |= bit
        assert sorted((positive.bit_count(), negative.bit_count())) == [2, 3]
        for u, v in combinations(local, 2):
            neighbors[u] |= v
            neighbors[v] |= u
            moves[u | v] = (positive, negative)

    @cache
    def successors(mesh):
        # Every move has two old tetrahedra sharing three labels.
        # Their union identifies the five labels of a unique circuit.
        graph = {u: neighbors[u] & mesh for u in bits(mesh)}
        flips = set()
        for u, adjacent in graph.items():
            for v in bits(adjacent & (u-1)):
                p, q = moves[u | v]
                if mesh & p == p or mesh & q == q:
                    flips.add(mesh ^ p ^ q)
        return flips

    @cache
    def hamiltonian(mesh, require_cycle):
        graph = {u: neighbors[u] & mesh for u in bits(mesh)}
        degree = {u: adj.bit_count() for u, adj in graph.items()}
        assert min(degree.values()) >= 1

        def connected(rest):
            reached = frontier = rest & -rest
            while frontier:
                next_nodes = 0
                for u in bits(frontier):
                    next_nodes |= graph[u]
                frontier = next_nodes & rest & ~reached
                reached |= frontier
            return reached == rest

        if require_cycle and (min(degree.values()) < 2 or
                              any(not connected(mesh ^ u) for u in graph)):
            return False
        if sum(v == 1 for v in degree.values()) > 2:
            return False

        for start in sorted(graph, key=degree.get):
            @cache
            def visit(v, rest):
                if not rest:
                    return not require_cycle or bool(graph[v] & start)
                options = graph[v] & rest
                if not options or not connected(rest):
                    return False
                if require_cycle and not (graph[start] & rest):
                    return False
                return any(visit(w, rest ^ w) for w in bits(options))

            result = visit(start, mesh ^ start)
            visit.cache_clear()
            if result:
                return True
            if require_cycle or degree[start] == 1:
                # A cycle may start anywhere. A leaf has to be an endpoint
                # of any spanning path, which can be traversed either way.
                return False
        return False

    def distances(initial, maximum):
        visited, layer = {initial}, {initial}
        first_path = None
        for depth in range(maximum+1):
            if first_path is None and any(hamiltonian(t, False) for t in layer):
                first_path = depth
            if any(hamiltonian(t, True) for t in layer):
                return first_path, depth, len(visited)
            following = set()
            for mesh in layer:
                following.update(successors(mesh))
            layer = following - visited
            visited.update(layer)
        raise AssertionError(("no cycle through depth", maximum))

    a, b = n-2, n-1
    assert forced.bit_count() == 13*k - int(not circle)
    # In a block, choose nothing, the middle, the left side, the right
    # side or both sides. The circle distance claim concerns middle
    # flips alone. Labels in each circuit are sorted numerical indices.
    choices = {"-": (), "M": (3,), "L": (2,), "R": (4,), "B": (2, 4)}
    for plan in product("-M" if circle else choices, repeat=k):
        initial = forced
        middle = plan.count("M")
        side = 0
        for s, design in enumerate(plan):
            for j in choices[design]:
                center = 6*s + j
                support = [center-1, center, center+1, a, b]
                patch = sum(cells[t] for t in combinations(support, 4))
                assert (initial & patch).bit_count() == 3
                initial ^= patch
                side += int(j != 3)
        expected_cycle = k-middle if circle else 2*k+middle-side
        path, cycle, count = distances(initial, expected_cycle)
        assert cycle == expected_cycle
        if not side:
            assert path == max(0, k-middle-int(circle))
        print("circle" if circle else "chain", k, "".join(plan),
              "path", path, "cycle", cycle, "states through cycle depth", count)
    successors.cache_clear()
    hamiltonian.cache_clear()


if __name__ == "__main__":
    check(1, False)
    check(2, True)
    check(2, False)
