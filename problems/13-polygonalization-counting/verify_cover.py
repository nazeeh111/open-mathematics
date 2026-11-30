"""Compare curved-lift targets and straight invariant polygon counts."""

from itertools import combinations, pairwise, permutations, product

from count import crosses, is_simple, orientation


def cycles(size):
    for tail in permutations(range(1, size)):
        if tail[0] < tail[-1]:
            yield (0,) + tail + (0,)


def dot(a, b, metric=1):
    return a[0] * b[0] + metric * a[1] * b[1]


def winding(points, cycle):
    origin = (0, 0)
    total = 0
    for u, v in pairwise(cycle):
        a, b = points[u], points[v]
        side = orientation(a, b, origin)
        assert side or dot(a, b) > 0
        total += a[1] <= 0 < b[1] and side > 0
        total -= b[1] <= 0 < a[1] and side < 0
    return total


def power_orbits(roots, prime):
    if prime == 2:
        base = tuple((x*x - y*y, 2*x*y) for x, y in roots)
        cover = roots + tuple((-x, -y) for x, y in roots)
    else:
        assert prime == 3
        # Interpret (x,y) as the complex coordinate x + i*y*sqrt(3).
        # Scale all lifted coordinates by 2 to keep them integral.
        base = tuple((x*(x*x - 9*y*y), 3*y*(x*x - y*y)) for x, y in roots)
        cover = (
            tuple((2*x, 2*y) for x, y in roots)
            + tuple((-x - 3*y, x - y) for x, y in roots)
            + tuple((-x + 3*y, -x - y) for x, y in roots)
        )
    for points in (base, cover):
        assert all(orientation(*triple) for triple in combinations(points, 3))
    return base, cover


def lift(cycle, prime, offsets):
    n = len(cycle) - 1
    assert sum(offsets) % prime
    result = [0]
    sheet = 0
    for (_, to), offset in zip(tuple(pairwise(cycle)) * prime, offsets * prime):
        sheet = (sheet + offset) % prime
        result.append(to + sheet * n)
    assert result[0] == result[-1] and len(set(result[:-1])) == prime * n
    return tuple(result)


def canonical_edges(cycle):
    return frozenset(frozenset(edge) for edge in pairwise(cycle))


def check_count(roots, prime, expected):
    base, cover = power_orbits(roots, prime)
    n = len(roots)
    orbit_size = n * prime
    fixed_full = set()
    full_count = 0
    for cycle in cycles(orbit_size):
        if not is_simple(cover, cycle):
            continue
        full_count += 1
        edges = canonical_edges(cycle)
        rotated = frozenset(frozenset((v + n) % orbit_size for v in edge) for edge in edges)
        if rotated == edges:
            fixed_full.add(edges)

    fixed_quotient = set()
    quotient_counts = []
    enclosed = 0
    for c in cycles(n):
        enclosed += is_simple(base, c) and winding(base, c) != 0
        offsets_valid = []
        for offsets in product(range(prime), repeat=n):
            if not sum(offsets) % prime:
                continue
            candidate = lift(c, prime, offsets)
            if is_simple(cover, candidate):
                edges = canonical_edges(candidate)
                assert edges not in fixed_quotient
                fixed_quotient.add(edges)
                offsets_valid.append(offsets)
        quotient_counts.append(tuple(offsets_valid))

    assert fixed_full == fixed_quotient
    assert full_count % prime == len(fixed_full) % prime
    assert (full_count, len(fixed_full), enclosed) == expected
    assert full_count % prime != enclosed % prime
    print(f"p={prime}: ordinary count {full_count}, fixed count {len(fixed_full)}, "
          f"base enclosing count {enclosed}")
    return tuple(quotient_counts)


def nearest_offsets(cycle, cover, prime):
    size = len(cycle) - 1
    metric = 3 if prime == 3 else 1
    result = []
    for a, b in pairwise(cycle):
        scores = [dot(cover[a], cover[b + shift * size], metric) for shift in range(prime)]
        best = max(scores)
        assert scores.count(best) == 1
        result.append(scores.index(best))
    return tuple(result)


def check_straightening():
    first = ((3, 3), (3, 1), (5, 8), (-9, 8))
    second = ((6, 7), (6, 6), (-3, 9), (7, 2))
    cycle = (0, 1, 2, 3, 0)
    base, cover = power_orbits(first, 2)
    assert is_simple(base, cycle) and winding(base, cycle) == 1
    nearest = lift(cycle, 2, nearest_offsets(cycle, cover, 2))
    assert nearest == (0, 1, 2, 3, 4, 5, 6, 7, 0)
    assert crosses(cover, (1, 2), (7, 0))

    base, cover = power_orbits(second, 2)
    assert crosses(base, (1, 2), (3, 0))
    nearest = lift(cycle, 2, nearest_offsets(cycle, cover, 2))
    assert nearest == (0, 1, 2, 7, 4, 5, 6, 3, 0)
    assert is_simple(cover, nearest)
    print("Nearest lifts can add or remove a proper crossing.")


if __name__ == "__main__":
    two = check_count(((-4, 7), (7, 9), (3, 7), (-3, 1)), 2, (122, 8, 1))
    assert tuple(map(len, two)) == (4, 3, 1)
    three = check_count(((-4, 2), (-4, 6), (5, 8)), 3, (99, 3, 1))
    assert three == (((0, 0, 2), (0, 1, 0), (1, 1, 2)),)
    check_straightening()
