"""Independent global enumeration of the moving-apex minimum and its multiplicity.

Run "python3 -B global_loss.py" with Python 3.10 or later and assertions enabled.
The only input is coord-3.txt next to this file. The script uses its 26 base
sites, replaces the last point by the moving apex and reconstructs both hulls
from supporting triples. It needs only the Python standard library.

For each of 0, tau and 1 we test all positive nonoriginal tetrahedra on the 27
vertices. A subset of cells is represented by a bit mask. A set of mesh cells
is counted once regardless of the number of traversals. We enumerate up to
loss four at 0 and tau and up to loss three at 1. The search imposes no
restriction on the location of the lost cells or the moves producing a mesh.
"""
from ast import literal_eval
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache, lru_cache
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

APEX = 26
OPENING = (7, 9, 10)
FLAT = (7, 12, 15, APEX)
TAU = Fraction(1634296, 2677179)
VERTICES = range(27)


def volume(a, b, c, d):
    """Six times the signed volume of the ordered tetrahedron."""
    x, y, z = (b[k] - a[k] for k in range(3))
    u, v, w = (c[k] - a[k] for k in range(3))
    r, s, t = (d[k] - a[k] for k in range(3))
    return x * (v * t - w * s) + y * (w * r - u * t) + z * (u * s - v * r)


def geometry():
    points = literal_eval(Path(__file__).with_name("coord-3.txt").read_text("ascii"))
    assert len(points) == 27
    assert all(len(q) == 3 and all(type(x) is int for x in q) for q in points)
    assert tuple(i for i, q in enumerate(points[:APEX]) if q[2] == 0) == OPENING
    assert all(q[2] <= 0 for q in points[:APEX])

    def endpoint(y):
        points[APEX] = (1000, y, 1)
        return {s: volume(*(points[i] for i in s)) for s in combinations(VERTICES, 4)}

    lo, hi = endpoint(1874), endpoint(1875)
    assert all(lo.values()) and all(hi.values())
    assert {s for s in lo if lo[s] * hi[s] < 0} == {FLAT}
    assert (lo[FLAT], hi[FLAT]) == (3268592, -2085766)
    # The apex occurs at most once per determinant. All values at tau are
    # multiplied by the same positive denominator to keep them integral.
    a, b = TAU.numerator, TAU.denominator
    wall = {s: (b - a) * lo[s] + a * hi[s] for s in lo}
    assert {s for s in wall if not wall[s]} == {FLAT}
    return lo, wall, hi


def side(det, face, v):
    """Orientation in the order of the sorted face followed by v."""
    s = tuple(sorted((*face, v)))
    return (-1) ** (3 - s.index(v)) * det[s]


def hull(det, n):
    faces = set()
    for f in combinations(range(n), 3):
        values = [side(det, f, v) for v in range(n) if v not in f]
        if min(values) >= 0 or max(values) <= 0:
            assert 0 not in values
            faces.add(f)
    edges = Counter(e for f in faces for e in combinations(f, 2))
    assert set(edges.values()) == {2} and set().union(*faces) == set(range(n))
    assert n - len(edges) + len(faces) == 2
    return faces


def circuits(det):
    """Record the two opposed supports in every minimal affine dependence.

    All points are extreme, so no three are collinear and every support has
    four or five sites. The signed maximal minors of five homogeneous rows
    give the dependence. At tau a fifth point outside the exceptional plane
    gives the four-site dependence with zero coefficient at the fifth site.
    """
    opposed = defaultdict(set)
    flat_pairs = set()
    for a, b, c, d, e in combinations(VERTICES, 5):
        sites = (a, b, c, d, e)
        coeff = (det[b, c, d, e], -det[a, c, d, e], det[a, b, d, e],
                 -det[a, b, c, e], det[a, b, c, d])
        pos = tuple(i for i, x in zip(sites, coeff) if x > 0)
        neg = tuple(i for i, x in zip(sites, coeff) if x < 0)
        assert sorted((len(pos), len(neg))) in ([2, 2], [2, 3])
        if len(pos) == len(neg):
            assert tuple(sorted(pos + neg)) == FLAT
            flat_pairs.add(tuple(sorted((pos, neg))))
        opposed[pos].add(neg)
        opposed[neg].add(pos)
    assert len(flat_pairs) == (1 if det[FLAT] == 0 else 0)
    return opposed


def parts(t):
    yield from combinations(t, 2)
    yield from combinations(t, 3)


def conflicts(reference, opposed):
    """Return a function mapping T to the mask of cells incompatible with T.

    Two tetrahedra meet outside their common face exactly when one contains
    one side of a circuit and the other contains the opposite side. Indeed,
    subtract two convex representations of such a point and cancel shared
    mass. Among nonzero dependences respecting these signs take one of
    minimal support. A nonproportional relation on that support would let
    us vary coefficients until one vanishes, keeping the other signs.
    This contradicts minimality, so the support is a circuit.
    Conversely the two disjoint convex combinations supplied by a circuit
    cannot both represent a point on the shared face, by uniqueness of
    barycentric coordinates within each tetrahedron.
    """
    owners = defaultdict(int)
    for i, t in enumerate(reference):
        for part in parts(t):
            owners[part] |= 1 << i
    blocked = defaultdict(int)
    for part, mask in owners.items():
        for other in opposed[part]:
            blocked[other] |= mask

    def forbidden(t):
        result = 0
        for part in parts(t):
            result |= blocked[part]
        return result

    return forbidden


def bits(mask):
    """Indices of set bits."""
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


@lru_cache(32768)
def options(neighbors, required):
    return tuple((i, j) for i, j in combinations(bits(neighbors), 2)
                 if ((1 << i) | (1 << j)) & required == required)


def path(adj, a, b):
    """Find a spanning path a to b by contracting vertices of a spanning cycle."""
    n = len(adj)
    assert n >= 2
    if a == b:
        return None
    if n == 2:
        return [a, b] if adj[a] >> b & 1 else None

    # Mark ab as compulsory, adding it if absent. A Hamiltonian path cannot
    # already use this edge when n > 2. Removing it opens the completed cycle.
    required = [0] * n
    required[a], required[b] = 1 << b, 1 << a

    def visit(active):
        if active.bit_count() == 3:
            triangle = list(bits(active))
            if all(((adj[v] & active) | required[v]).bit_count() == 2 for v in triangle):
                return triangle
            return None

        # At one vertex try every possible pair of cycle neighbors containing
        # all its compulsory edges. The smallest list is only a search heuristic.
        best = None
        for u in bits(active):
            choices = options((adj[u] & active) | required[u], required[u])
            if not choices:
                return None
            if best is None or len(choices) < len(best):
                best, v = choices, u
                if len(best) == 1:
                    break

        # Suppress v and require the edge ij in place of the path i-v-j.
        # An existing optional ij would close a triangle with i-v-j, so
        # it cannot also occur. At every size above three, contraction and
        # expansion give inverse operations on cycles using the chosen pair.
        bit = 1 << v
        for i, j in best:
            left, right = required[i], required[j]
            if left >> j & 1:
                # The three compulsory edges would close a proper subcycle.
                continue
            required[i] = (left & ~bit) | (1 << j)
            required[j] = (right & ~bit) | (1 << i)
            smaller = active ^ bit
            cycle = visit(smaller)
            required[i], required[j] = left, right
            if cycle:
                k = cycle.index(i)
                if cycle[k - 1] == j:
                    cycle.insert(k, v)
                else:
                    assert cycle[(k + 1) % len(cycle)] == j
                    cycle.insert(k + 1, v)
                return cycle
        return None

    all_nodes = (1 << n) - 1
    cycle = visit(all_nodes)
    if not cycle:
        return None
    k = cycle.index(a)
    step = 1 if cycle[k - 1] == b else -1
    order = [cycle[(k + i * step) % n] for i in range(n)]
    assert order[0] == a and order[-1] == b and sorted(order) == list(range(n))
    assert all(adj[i] >> j & 1 for i, j in zip(order, order[1:]))
    return order


@cache
def support_count(adj, ends):
    return sum(path(adj, i, j) is not None for i, j in combinations(ends, 2))


def turns(mesh, boundary, det):
    """Check incidences and orientation, then find the number of served pairs."""
    incident = defaultdict(list)
    edges = set()
    for i, cell in enumerate(mesh):
        assert det[cell]
        for f in combinations(cell, 3):
            incident[f].append(i)
        edges.update(combinations(cell, 2))
    assert {f for f, owners in incident.items() if len(owners) == 1} == boundary
    assert 27 - len(edges) + len(incident) - len(mesh) == 1
    adj = [0] * len(mesh)
    for face, owners in incident.items():
        if len(owners) == 1:
            continue
        i, j = owners
        a, = set(mesh[i]) - set(face)
        b, = set(mesh[j]) - set(face)
        assert side(det, face, a) * side(det, face, b) < 0
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    ends = tuple(incident[(*e, APEX)][0] for e in combinations(OPENING, 2))
    return support_count(tuple(adj), ends)


def fillings(old, det, opposed, limit):
    """Enumerate all geometric fillings by their conflicts with the cone.

    In an actual mesh, the union of conflicts of all new cells is exactly
    the lost set. No retained cell may be blocked. Every missing cell has
    some interior point in the interior of a new cell, since a finite union
    of faces cannot cover its interior. Such a new cell blocks it.
    """
    blocked = conflicts(old, opposed)
    assert all(not blocked(t) for t in old)
    previous = set(old)
    cells, losses = [], []
    for t, d in det.items():
        if t in previous or not d:
            continue
        mask = blocked(t)
        assert mask.bit_count() >= 2
        if mask.bit_count() <= limit:
            cells.append(t)
            losses.append(mask)

    # Form all possible unions without assuming connectivity or a cavity.
    unions = {0}
    for mask in set(losses):
        unions |= {u | mask for u in unions if (u | mask).bit_count() <= limit}
    blocked = conflicts(cells, opposed)
    banned = [blocked(t) for t in cells]
    assert all(not (banned[i] >> i & 1) for i in range(len(cells)))
    assert all((banned[i] >> j & 1) == (banned[j] >> i & 1)
               for i, j in combinations(range(len(cells)), 2))

    # Visit pairwise compatible subsets in increasing index order. Their
    # cells lie in the hull. Exact equality of volumes implies coverage
    # because any relatively open gap in the hull has positive volume.
    def extend(available, need, selected):
        if not need:
            yield selected
            return
        while available:
            bit = available & -available
            available ^= bit
            i = bit.bit_length() - 1
            size = abs(det[cells[i]])
            if size <= need:
                yield from extend(available & ~banned[i], need - size, selected + (i,))

    for lost in sorted(unions - {0}):
        allowed = sum(1 << i for i, mask in enumerate(losses) if not (mask & ~lost))
        missing = frozenset(old[i] for i in bits(lost))
        need = sum(abs(det[t]) for t in missing)
        for selected in extend(allowed, need, ()):
            touched = 0
            for i in selected:
                touched |= losses[i]
            assert touched == lost
            yield missing, frozenset(cells[i] for i in selected)


def flip_route(missing, replacement, opposed, avoid_flat):
    """Additional positive check used only after a mesh has been counted.

    Reverse a strict flip by removing the three cells around an edge.
    A circuit with that pair opposed to the other three sites means the
    edge pierces the open triangle. The two triangulations fill the same
    convex bipyramid. Avoiding the flat four sites in each five-site
    move on the left keeps every move strict through the transition.
    """
    def undo(group):
        if len(group) <= len(missing):
            return group == missing
        fans = defaultdict(list)
        for t in group:
            for e in combinations(t, 2):
                fans[e].append(t)
        for edge, cells in fans.items():
            if len(cells) != 3:
                continue
            rim = tuple(sorted(set().union(*cells) - set(edge)))
            if len(rim) != 3 or rim not in opposed[edge]:
                continue
            if avoid_flat and set(FLAT) <= set(edge + rim):
                continue
            pair = {tuple(sorted((*rim, v))) for v in edge}
            if pair.isdisjoint(group) and undo((group - set(cells)) | pair):
                return True
        return False

    return undo(replacement)


def components(lost):
    """Classify a loss by face adjacency after the geometric search."""
    todo = set(lost)
    sizes = []
    while todo:
        part = {todo.pop()}
        while True:
            joined = {v for u in part for v in todo if len(set(u) & set(v)) == 3}
            if not joined:
                break
            part.update(joined)
            todo.difference_update(joined)
        sizes.append(len(part))
    return tuple(sorted(sizes))


def census(t, det, wall):
    base = hull(det, APEX)
    boundary = hull(det, APEX + 1)
    assert OPENING in base and len(base) == 48
    far = base - {OPENING}
    assert boundary == far | {(*e, APEX) for e in combinations(OPENING, 2)}
    old = sorted((*f, APEX) for f in far)
    assert turns(old, boundary, det) == 0
    total = sum(abs(det[s]) for s in old)
    assert total == sum(abs(det[tuple(sorted((*f, 0)))]) for f in boundary if 0 not in f)
    limit = 3 if t == 1 else 4
    opposed = circuits(det)
    counts = defaultdict(Counter)
    winners = set()
    seen = set()
    for lost, new in fillings(old, det, opposed, limit):
        mesh = tuple(sorted((set(old) - lost) | new))
        assert mesh not in seen
        seen.add(mesh)
        # With signs fixed, circuit conflicts are fixed. On either side of
        # tau the volume deficit of a compatible family is nonnegative and
        # affine. An interior zero forces equality at both ends. Conversely
        # we check equality at tau for each endpoint solution, which makes
        # it a filling throughout that open side. At tau we search afresh.
        assert sum(abs(wall[s]) for s in new) == sum(abs(wall[s]) for s in lost)
        k = turns(mesh, boundary, det)
        counts[components(lost)][k] += 1
        if k == 3:
            assert len(lost) == limit
            assert flip_route(lost, new, opposed, t != 1)
            winners.add(mesh)

    expected = {(2,): [0, 11, 30, 0], (3,): [0, 6, 52, int(t == 1)]}
    if t != 1:
        expected[(4,)] = [12, 48, 124, 12]
        expected[(2, 2)] = [11, 53, 278, 330]
    observed = {shape: [row[k] for k in range(4)] for shape, row in counts.items()}
    assert observed == expected, observed
    tested = sum(d != 0 for d in det.values()) - len(old)
    print(f"t = {t}. Tested {tested} positive nonoriginal tetrahedra.")
    for shape in expected:
        label = "+".join(map(str, shape))
        print(f"  Loss {label}. Counts by 0, 1, 2, 3 served pairs = {observed[shape]}")
    print(f"  Minimum loss {limit}, minimizers {len(winners)}.", flush=True)
    return winners


def main():
    lo, wall, hi = geometry()
    left = census(0, lo, wall)
    exact = census(TAU, wall, wall)
    right = census(1, hi, wall)
    assert left == exact and len(left) == 342
    sizes = Counter(map(len, left))
    assert sizes == {49: 331, 50: 3, 51: 4, 52: 3, 53: 1}
    print("Left counts for 49 through 53 cells =", [sizes[i] for i in range(49, 54)])
    only, = right
    assert len(only) == 49 and FLAT in only
    print("The same 342 labeled meshes minimize at 0 and tau. "
          "The unique minimizer at 1 uses the tetrahedron that flattens at tau.")


if __name__ == "__main__":
    main()
