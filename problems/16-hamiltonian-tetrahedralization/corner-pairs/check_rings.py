"""Exact marked traversals for octagonal rings, both flat and simplicial."""

from fractions import Fraction

from mesh import check_intersections, crossing, orders, support_tests, verify
from tubeproof import audit, direct_assignment, make
from verify_separated import check_sphere


def coordinates(n, twist):
    # Multiply the paper's coordinates by 300000. The twist angle
    # parameter is epsilon = twist / 100000.
    q = [(2, -1), (2, 1), (1, 2), (-1, 2), (-2, 1), (-2, -1), (-1, -2), (1, -2)]
    M = 100000
    r = [(0, 0, 3 * M)]
    for i in range(1, n + 1):
        h = 3 * i * (n + 1 - i)
        r.extend(
            (h * (M * x - i * twist * y), h * (M * y + i * twist * x), 3 * M * (1 - i))
            for x, y in q
        )
    r.extend([(0, 0, -3 * n * M), ((4 * n + 1) * M, 0, M)])
    return r


def check_parameters(q, n):
    """Verify the three displayed intersection formulas in the flat model."""
    P = Fraction(4 * n + 1, 3)
    a, b, p = 0, len(q) - 2, len(q) - 1

    def site(i, j):
        return 1 + 8 * (i - 1) + j % 8

    def intersection(start, end, t, v, w, tau, mu, nu):
        assert 0 < t < 1 and min(tau, mu, nu) > 0 and tau + mu + nu == 1
        for k in range(3):
            assert (1 - t) * q[start][k] + t * q[end][k] == tau * q[p][k] + mu * q[v][
                k
            ] + nu * q[w][k]

    tau = Fraction(3, 2 * n + 1)
    nu = P * tau / (2 * n)
    intersection(
        a, site(2, 2), (3 - tau) / 6, site(1, 2), site(1, 3), tau, 1 - tau - nu, nu
    )
    h = n - Fraction(2, 3)
    for j, lam, rho in ((5, -2 * P / 3, P / 3), (7, -P / 3, 2 * P / 3)):
        tau = 1 / ((n - 1) * h + n - lam - rho)
        mu = -tau * lam / n
        intersection(
            b,
            site(n - 1, j + 1),
            (1 + tau * h) / 2,
            site(n, j),
            site(n, j + 1),
            tau,
            mu,
            1 - tau - mu,
        )


def trial(n, twist):
    assert n >= 3 and n % 8 == 3 and twist in (0, 1)
    triangles, _, sides, names = make(8, n)
    _, _, factors, repairs = audit(8, n, certify=True)
    info = check_sphere(triangles)
    q = coordinates(n, twist)
    F = names["c", 0]
    root = (1, 0, 2)
    # Determine the exact fourth coplanar vertex on every band triangle.
    flat = {}
    if not twist:
        check_parameters(q, n)
        for i in range(1, n):
            for j in range(8):
                f, g = names["t", i, j], names["u", i, j]
                flat[f] = set(triangles[g]) - set(triangles[f])
                flat[g] = set(triangles[f]) - set(triangles[g])
    support_tests(q, triangles, F, flat)
    for f, g in sides:
        *_, strict = crossing(q, triangles, f, g)
        assert strict == (not flat.get(f) or not flat.get(g))

    assigned = {f: v for comp in factors for f, v, slot in comp}
    route, skipped = orders(q, triangles, info, F, root, assigned, repairs)
    verify(q, triangles, F, root, route)
    strict = len(route) - (len(triangles) - 1)
    if twist:
        assert strict == len(skipped)
    if n in (3, 11, 19):
        expected = {3: (48, 50, 3), 11: (176, 212, 37), 19: (304, 360, 57)}[n]
        assert (len(route), len(skipped)) == (expected[twist], expected[2])

    # Alternating every component the other way realizes all alternative
    # entries. For each of the three printed sizes this is the only other
    # matching, because just one component has two or more slots.
    if n in (3, 11, 19):
        assert sum(len(comp) > 1 for comp in factors) == 1
    other = {
        comp[(i + 1) % len(comp)][0]: v
        for comp in factors
        for i, (_, v, _) in enumerate(comp)
    }
    alternate, omitted = orders(q, triangles, info, F, root, other, repairs)
    verify(q, triangles, F, root, alternate)
    assert (
        len(alternate) == len(triangles) - 1 + len(omitted)
        if twist
        else len(alternate) >= len(triangles) - 1
    )

    # The unrestricted construction targets the same pair at b.
    direct = direct_assignment(8, n, triangles, names, (1 - n) % 8)
    cone, none = orders(q, triangles, info, F, root, direct, {})
    assert not none and len(cone) == 16 * n - 1
    verify(q, triangles, F, root, cone)
    print(
        "rings",
        n,
        "twist",
        twist,
        "slot cells",
        len(route),
        "omissions",
        len(skipped),
        "strict exchanges",
        strict,
        "alternate slot cells",
        len(alternate),
        "original cones",
        len(cone),
    )


def check_clipping():
    """Valid and invalid pairs, including coplanar overlaps and crossings."""
    cell = (0, 1, 2, 3)
    q = [
        (0, 0, 0),
        (4, 0, 0),
        (0, 4, 0),
        (0, 0, 4),
        (0, 0, -4),
        (8, 0, 0),
        (0, 8, 0),
        (0, 0, 8),
        (-4, 0, 0),
        (0, -4, 0),
        (2, 2, -1),
        (2, 2, 1),
        (5, 2, 1),
        (2, 5, 1),
        (1, 1, 0),
    ]
    for other in ((0, 1, 2, 4), (0, 1, 9, 4), (0, 8, 9, 4)):
        check_intersections(q, [cell, other])
    for other in ((0, 5, 6, 7), (0, 1, 2, 7), (10, 11, 12, 13), (0, 1, 14, 4)):
        try:
            check_intersections(q, [cell, other])
        except AssertionError:
            continue
        raise AssertionError(("invalid pair accepted", cell, other))


if __name__ == "__main__":
    check_clipping()
    for n in (3, 11, 19):
        for twist in (0, 1):
            trial(n, twist)
