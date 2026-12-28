"""Exact 17-point example for the single-exception theorem."""

from math import lcm

from mesh import orders, support_tests, verify
from tubeproof import make
from verify_separated import check_sphere, det2, det3, solve


def check():
    # Use paper numbering 4j through 4j+3 for cap, two band faces and cap.
    t, _, _, names = make(7, 2)
    t = [
        t[names[a]]
        for j in range(7)
        for a in [("c", j), ("t", 1, j), ("u", 1, j), ("d", j)]
    ]
    owner, stars, nbr = check_sphere(t)
    assert t[0] == (0, 1, 2) and owner[0, 2] == 4
    coords = [
        (0, 0, 92),
        (46, 0, 92),
        (0, 46, 92),
        (5, 19, 61),
        (6, 10, 62),
        (7, 7, 63),
        (10, 6, 62),
        (19, 5, 61),
        (18, 18, 49),
        (9, 22, 52),
        (8, 15, 52),
        (9, 11, 54),
        (11, 9, 54),
        (15, 8, 52),
        (22, 9, 52),
        (13, 13, 46),
    ]
    for i, (a, b, c) in enumerate(t):
        assert det2(coords[a], coords[b], coords[c]) * (1 if i == 0 else -1) > 0
        for d in range(16):
            if d not in (a, b, c):
                assert det3(coords[a], coords[b], coords[c], coords[d]) < 0
    banned = [
        (6, 9),
        (8, 9),
        (16, 17),
        (16, 17),
        (24, 25),
        (1, 2),
        (5, 6),
        (7, 11),
        (13, 14),
        (15, 19),
        (21, 22),
        (22, 23),
    ]
    choices = [
        [(4, 8)],
        [(10, 9), (12, 13), (13, 12)],
        [(12, 13), (13, 12), (14, 17)],
        [(18, 17), (20, 21), (21, 20)],
        [(20, 21), (21, 20), (22, 25)],
        [(3, 2), (26, 27), (27, 26)],
        [(2, 3), (3, 7), (7, 6)],
        [(6, 7), (9, 6), (10, 11)],
        [(10, 11), (11, 15), (15, 11)],
        [(14, 15), (17, 14), (18, 19)],
        [(18, 19), (19, 23), (23, 19)],
        [(25, 22), (26, 27), (27, 26)],
    ]

    def allowed(v):
        if v in [0, 1, 2, 15]:
            return set()
        S = stars[v]
        return {
            f
            for j, f in enumerate(S)
            if f not in banned[v - 3] and 4 not in [S[j - 1], S[(j + 1) % 5]]
        }

    palettes = {}
    for v in range(3, 15):
        S = stars[v]
        assert len(S) == 5
        assert allowed(v) == {f for f, _ in choices[v - 3]}
        L = list(range(5))
        for f in banned[v - 3]:
            j = S.index(f)
            L[(j + 1) % 5] = L[j - 1]
        palettes[v] = L
        for f, g in choices[v - 3]:
            a, b = set(t[f]) & set(t[g])
            assert g != 0 and v in (a, b)
            (c,) = set(t[f]) - {a, b}
            (d,) = set(t[g]) - {a, b}
            assert g not in allowed(d)
            assert (
                det2(coords[c], coords[d], coords[a])
                * det2(coords[c], coords[d], coords[b])
                < 0
            )
    common = lcm(*(h for x, y, h in coords))
    q = [
        (x * (common // h), y * (common // h), 46 * (common // h)) for x, y, h in coords
    ]
    q.append((0, 0, 0))
    support_tests(q, t, 0, {})
    repairs = {(v, f): g for v, row in enumerate(choices, 3) for f, g in row}
    paths = []
    good = []
    for w in sorted(nbr[15]):
        r = solve(
            t, 0, {15: (owner[15, w], owner[w, 15])}, palettes, (owner, stars, nbr)
        )
        if r:
            good.append(w)
            own = {f: v for v, pair in r.items() for f in pair}
            route, skipped = orders(
                q, t, (owner, stars, nbr), 0, (0, 1, 2), own, repairs
            )
            verify(q, t, 0, (0, 1, 2), route)
            assert len(route) == 27 + len(skipped)
            paths.append(len(route))
    assert good == list(range(8, 15))
    print("heptagonal marked path lengths in spoke order:", paths)
    print(
        "heptagonal example: all supports and",
        sum(map(len, choices)),
        "gap-neighbor tests, feasible spokes",
        good,
    )


if __name__ == "__main__":
    check()
