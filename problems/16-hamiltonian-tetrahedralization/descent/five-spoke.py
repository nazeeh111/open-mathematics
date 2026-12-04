"""Classify projected five-spoke stars for prescribed apex-side ports 01,23.

The five rim labels run counterclockwise about their strict kernel point O.
Adjacent ports already route along the old five-cycle. By cyclic relabeling
and reflection every other unordered choice reduces to ports 01,23.

Completeness. A planar configuration supplies twenty alternating signs of
three-point determinants. Successive sectors at O are positive and contain
no other ray. Among the three products in a pivoted Grassmann-Pluecker
identity either all are zero or both signs occur. For four affine points
the alternating three-point minors sum to zero, so they satisfy the same
sign test. The recursion branches on every remaining sign and discards only
violations of these necessary identities. The bounded integer-coordinate
search then realizes *every* surviving signature. No oriented-matroid
realization theorem or generic perturbation is used.

Projected library. Every triangulation of a pentagon is one of its five
fans. Strictly positive oriented fan triangles suffice: their boundary
chains sum to the simple polygon, so every generic interior point has
multiplicity one and every exterior point has multiplicity zero. Each
triangle is represented by both pole cells. Optionally replace a single
triangle or a pair sharing a diagonal by sectors about the pole axis when
O sees every boundary side from its strictly inward side. For a candidate,
depth-first search covers all cells via triangular faces with both ends at
the prescribed u-side ports. This library tests combinatorial paths. It
does not assume arbitrary lifted rim triangles separate the poles.

Geometric certification by ear removal. When an opposite chord crosses a
spoke strictly in projection, the chord meets the spatial cone on the
spoke, on or before its boundary segment. Remove the ear by the strict
two-to-three flip or the coplanar base switch as in four-spoke.md. The
remaining star still consists of cones about the original axis, and all
surviving spoke segments remain in the hull boundary. If the final
triangle contains O, its lifted triangle crosses the open pole segment
(extreme endpoints), allowing the two-pole triangulation. For an aligned
diagonal at the four-star stage, use the two-pyramid diagonal change.

In a marked star the genuine spokes are the edges of the original polytope
emanating from its vertex a. Consecutive genuine spokes bound one true
facet at a, with intermediate artificial spokes lying in that facet.
A crossed chord gives a flat switch exactly when the entire angular arc
from its left end through its projected ear tip to its right end is in
one such facet. Necessity follows by a supporting plane through the point
where two open boundary segments meet: it contains all four endpoints.
The crossed angular arc is the shorter interval, so all its intermediate
sectors lie in the facet. Sufficiency follows by coplanarity. In particular
all flips are strict when all five spokes are genuine. The marked counts
also allow some abstract facet masks that might have no spatial lift.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

ring = tuple(range(5))
origin, u = 5, 6
labels = tuple(range(6))
triples = list(combinations(labels, 3))
indices = {}
for i, t in enumerate(triples):
    for p in permutations(t):
        indices[p] = i, (-1) ** sum(x > y for x, y in combinations(p, 2))


def signature(signs, a, b, c):
    i, m = indices[a, b, c]
    return m * signs[i]


def orientations():
    # In any realizable configuration, for one fixed label p the signs of
    # [pij][pkl], -[pik][pjl], [pil][pjk] include both signs or all vanish.
    relations = []
    for pivot in labels:
        for a, b, c, d in combinations([x for x in labels if x != pivot], 4):
            terms = []
            for x, y, z, w, sign in [
                (a, b, c, d, 1),
                (a, c, b, d, -1),
                (a, d, b, c, 1),
            ]:
                i, m = indices[pivot, x, y]
                j, n = indices[pivot, z, w]
                terms.append((i, j, sign * m * n))
            relations.append(terms)
    radial = [i for i, t in enumerate(triples) if origin in t]
    rim = [i for i, t in enumerate(triples) if origin not in t]
    radial_rel = []
    at = {v: [] for v in rim}
    order = radial + rim
    for rel in relations:
        last = max([n for i, j, _ in rel for n in (i, j)], key=order.index)
        if last in at:
            at[last].append(rel)
        else:
            radial_rel.append(rel)

    def assign(pos):
        if pos == len(rim):
            for q in combinations(labels, 4):
                co = [
                    (-1) ** j * signs[indices[q[:j] + q[j + 1 :]][0]] for j in range(4)
                ]
                if any(co) and not min(co) < 0 < max(co):
                    return
            yield tuple(signs)
            return
        i = rim[pos]
        for value in (-1, 0, 1):
            signs[i] = value
            ok = True
            for rel in at[i]:
                terms = [signs[a] * signs[b] * m for a, b, m in rel]
                if min(terms) < 0 < max(terms):
                    continue
                if any(terms):
                    ok = False
                    break
            if ok:
                yield from assign(pos + 1)

    signs = [0] * len(triples)
    for j in ring:
        i, s = indices[origin, j, (j + 1) % 5]
        signs[i] = s
    variable = [i for i in radial if signs[i] == 0]
    for values in product((-1, 0, 1), repeat=len(variable)):
        for i, v in zip(variable, values):
            signs[i] = v

        def side(a, b):
            return signature(signs, origin, a, b)

        # All five radial directions are distinct. No other ray lies in a
        # positively oriented consecutive sector or agrees with its first ray.
        if any(
            side(a, c) >= 0 and side(c, (a + 1) % 5) >= 0
            for a in ring
            for c in ring
            if c not in (a, (a + 1) % 5)
        ):
            continue
        if any(
            any(t) and not min(t) < 0 < max(t)
            for t in (
                [signs[i] * signs[j] * m for i, j, m in rel] for rel in radial_rel
            )
        ):
            continue
        yield from assign(0)


def edge_cells(a, b):
    return frozenset((origin, u, a, b))


def crossing(signs, a, b, c, d):
    side = lambda i, j, k: signature(signs, i, j, k)
    return side(a, b, c) * side(a, b, d) < 0 and side(c, d, a) * side(c, d, b) < 0


def adjacent_ports(cells, requested):
    faces = [frozenset((u, j, (j + 1) % 5)) for j in requested]

    def visit(last, used):
        if len(used) == len(cells):
            return faces[1] <= last
        return any(
            visit(c, used | {c}) for c in cells if c not in used and len(c & last) == 3
        )

    return any(visit(c, {c}) for c in cells if faces[0] <= c)


@lru_cache(None)
def port_ok(cells):
    return adjacent_ports(cells, (0, 2))


def solve(signs, true_spokes=None):
    def search(poly, saved):
        star = tuple(edge_cells(x, y) for x, y in zip(poly, poly[1:] + poly[:1]))
        if port_ok(tuple(sorted(saved + star, key=sorted))):
            return True
        if len(poly) == 3:
            caps = tuple(frozenset((*poly, z)) for z in (u, origin))
            return port_ok(tuple(sorted(saved + caps, key=sorted)))
        for j, tip in enumerate(poly):
            left, right = poly[j - 1], poly[(j + 1) % len(poly)]
            smaller = poly[:j] + poly[j + 1 :]
            if crossing(signs, left, right, origin, tip):
                top = frozenset((u, left, tip, right))
                bottom = frozenset((origin, left, tip, right))
                if true_spokes is None:
                    alternatives = ((top,), (top, bottom))
                else:
                    steps = {(left + d) % 5 for d in range(1, (right - left) % 5)}
                    alternatives = (
                        ((top, bottom),) if steps & true_spokes else ((top,),)
                    )
                if all(search(smaller, saved + extra) for extra in alternatives):
                    return True
            elif len(poly) == 4 and signature(signs, origin, left, right) == 0:
                # The rays cannot agree and both neighbors see O on the diagonal.
                far = poly[(j + 2) % 4]
                patch = tuple(
                    frozenset((left, right, z, v))
                    for z in (u, origin)
                    for v in (tip, far)
                )
                if port_ok(tuple(sorted(saved + patch, key=sorted))):
                    return True
        return False

    return search(ring, ())


def simple_library(signs):
    # The projected (positive) triangulations. A geometric realization must
    # also verify its uncrossed rim triangle heights before using both cones.
    for center in ring:
        p = ring[center:] + ring[:center]
        ts = [(p[0], p[j], p[j + 1]) for j in (1, 2, 3)]
        if not all(signature(signs, *t) > 0 for t in ts):
            continue
        for take in [(), (0,), (1,), (2,), (0, 1), (1, 2)]:
            new = tuple(
                frozenset((*t, z))
                for j, t in enumerate(ts)
                if j not in take
                for z in (u, origin)
            )
            if take:
                chosen = set().union(*(set(ts[j]) for j in take))
                polygon = tuple(j for j in p if j in chosen)
                sides = list(zip(polygon, polygon[1:] + polygon[:1]))
                if not all(signature(signs, origin, x, y) > 0 for x, y in sides):
                    continue
                new += tuple(edge_cells(x, y) for x, y in sides)
            if port_ok(tuple(sorted(new, key=sorted))):
                return True
    return False


def planar_signature(pentagon):
    points = [*pentagon, (0, 0)]

    def orientation(i, j, k):
        (x, y), (a, b), (c, d) = (points[v] for v in (i, j, k))
        value = (a - x) * (d - y) - (b - y) * (c - x)
        return (value > 0) - (value < 0)

    return tuple(orientation(*t) for t in triples)


def realize(signatures):
    """Exhibit an integer-coordinate witness for every planar order type."""
    missing = signatures.copy()
    representatives = 0

    def cross(a, b):
        return a[0] * b[1] - a[1] * b[0]

    for radius in range(2, 7):
        pool = [
            p
            for p in product(range(-radius, radius + 1), repeat=2)
            if p[0] < 0 or p[1] < 0
        ]
        for scale in range(1, radius + 1):
            a, b = (scale, 0), (0, scale)
            for c in pool:
                if cross(b, c) <= 0:
                    continue
                for d in pool:
                    if cross(c, d) <= 0:
                        continue
                    for e in pool:
                        if cross(d, e) <= 0 or cross(e, a) <= 0:
                            continue
                        polygon = [a, b, c, d, e]
                        if planar_signature(polygon) not in missing:
                            continue
                        representatives += 1
                        for j in ring:
                            sequence = polygon[j:] + polygon[:j]
                            missing.discard(planar_signature(sequence))
                            reflected = [(x, -y) for x, y in reversed(sequence)]
                            missing.discard(planar_signature(reflected))
                        if not missing:
                            return representatives
    raise AssertionError(f"{len(missing)} abstract types lack a witness")


def simultaneous_ports(signatures, fixed_pair):
    """Recover the full compatibility graph for each fixed labeled geometry."""
    degree_counts = Counter()
    centers = Counter()
    for signs in signatures:
        # Every adjacent pair uses the old star cycle. Rotate each remaining
        # pair to 01 and 23; its two port indices originally were i and i+2.
        missing = []
        for i in ring:
            rename = tuple((j + i) % 5 for j in ring) + (origin,)
            rotated = tuple(
                signature(signs, rename[a], rename[b], rename[c]) for a, b, c in triples
            )
            if not fixed_pair[rotated]:
                missing.append({i, (i + 2) % 5})
        degrees = [4 - sum(v in edge for edge in missing) for v in ring]
        degree_counts[tuple(sorted(degrees))] += 1
        if missing:
            assert len(missing) == 2
            (center,) = missing[0] & missing[1]
            assert degrees[(center - 1) % 5] == degrees[(center + 1) % 5] == 4
            centers[center] += 1
    assert degree_counts == {(4, 4, 4, 4, 4): 841, (2, 3, 3, 4, 4): 100}
    assert centers == {i: 20 for i in ring}
    print(
        "All ten pairs succeed in 841 types. In each other type two missing"
        " pairs share one port; its two neighbors are universal (100 types)."
    )


def check():
    signatures = set(orientations())
    assert len(signatures) == 941
    orbit_count = realize(signatures)
    assert orbit_count == 107
    fixed_pair = {}
    by_uniformity = Counter()
    adversarial = Counter()
    marked = Counter()
    for signs in signatures:
        uniform = 0 not in signs
        planar = simple_library(signs)
        fixed_pair[signs] = solve(signs, set(ring))
        assert planar == fixed_pair[signs]
        if not planar:
            assert any(
                signature(signs, origin, i, j) == 0 for i, j in combinations(ring, 2)
            )
        by_uniformity[uniform, planar] += 1
        adversarial[uniform, solve(signs)] += 1
        for n in (3, 4, 5):
            for genuine in combinations(ring, n):
                # A genuine facet through a projects to a convex polygon with
                # a strictly convex corner at a and at every intermediate rim
                # vertex. These are necessary filters, not a liftability test.
                if any(
                    signature(signs, origin, i, j) <= 0
                    for i, j in zip(genuine, genuine[1:] + genuine[:1])
                ):
                    continue
                if any(
                    signature(signs, (i - 1) % 5, i, (i + 1) % 5) <= 0
                    for i in set(ring) - set(genuine)
                ):
                    continue
                marked[uniform, solve(signs, set(genuine))] += 1
    assert by_uniformity == {(True, True): 186, (False, True): 715, (False, False): 40}
    assert adversarial[True, True] == 157 and adversarial[False, True] == 560
    assert marked == {
        (True, True): 846,
        (True, False): 5,
        (False, True): 2606,
        (False, False): 119,
    }
    fixture = [(1, -2), (1, -1), (1, 0), (2, 3), (-1, 0)]
    assert planar_signature(fixture) in signatures
    assert not simple_library(planar_signature(fixture))
    print(
        f"{len(signatures)} realized labeled planar types, {orbit_count} dihedral classes"
    )
    print(
        "Ports 01 and 23, double-cone/substar library and exposed-spoke ear repairs:"
        " 186/186 uniform and 715/755 nonuniform."
    )
    simultaneous_ports(signatures, fixed_pair)
    print("Adversarial unknown flatness: 157/186 uniform and 560/755 nonuniform.")
    print(
        "Necessary facet-mask filters: 846/851 uniform and 2606/2725 nonuniform"
        " sign-mask pairs pass the adaptive ear check."
    )


if __name__ == "__main__":
    check()
