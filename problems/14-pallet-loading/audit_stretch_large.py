"""Independent checks of large, unexpanded tile addresses."""

from collections import Counter
from math import gcd
from random import Random

from track_bounds import Plan, decide, sharp, verify

from track_stretch import Neighbor, pieces, tile


def family(E):
    assert E >= 2
    f = 6 * E + 3
    a = 4 * E * f + 1
    return Plan(3, 4 * E, 2 * E - 1, 5 * E + 3, a, a + 4 * E, f + 1, f)


def addresses(P, d, g, rng, stats):
    args = P.upper, P.height, P.a, P.b, P.count
    assert verify(*args, P)
    assert P.layered == d and 3 <= P.k and P.t == P.k * d - g
    assert list(pieces(P)) == [(1, d, g)]
    R = Neighbor(P.k, d, g, P.s, P.h)
    assert R.table.delta >= 1
    stats["bits in longer wall"] = max(
        stats["bits in longer wall"], P.upper.bit_length()
    )
    stats["bits in shorter wall"] = max(
        stats["bits in shorter wall"], P.height.bit_length()
    )
    stats["bits in count"] = max(stats["bits in count"], P.count.bit_length())
    for j in (0, P.count // 2, P.count - 1, rng.randrange(P.count)):
        x, y, w, z = tile(P, j)
        assert (
            0 <= x < x + w <= P.upper
            and 0 <= y < y + z <= P.height
            and {w, z} == {P.a, P.b}
        )
        stats["tile queries"] += 1
    L = P.s + P.f
    for i in (0, P.t // 3, P.t - 2):
        r = rng.randrange(1, L - 1)
        b, o, v = R.packet(i, r)
        assert R.previous(i, r + 1) == v + b and 0 <= o <= d - b
        u = P.b - P.a
        for j in range(r - 1, r + 2):
            c, p, w = R.packet(i + 1, j)
            if (
                r * P.a + v * u < (j + 1) * P.a + (w + c) * u
                and j * P.a + w * u < (r + 1) * P.a + (v + b) * u
            ):
                assert o + b <= p
            stats["neighbor checks"] += 1
    print(
        "bit lengths K,d,g,s,W,H,N",
        *(x.bit_length() for x in (P.k, d, g, P.s, P.upper, P.height, P.count)),
        flush=True,
    )


def audit_family(E, rng, stats):
    d, g = 2 * E + 1, E
    P = family(E)
    assert not P.direct and P.minimum == P.upper
    assert P.rotated == d + 1 and gcd(P.a, P.b) == 1
    assert P.necessary == d and P.s * g - d * P.h == 1
    assert sharp(3, P.s, P.h) and sharp(3, d, g)
    for shift in (-1, 0):
        ans = decide(P.upper + shift, P.height, P.a, P.b, P.count)
        assert ans and ans.fits == (shift == 0)
        if not shift:
            assert ans.witness == P
        stats["family decisions"] += 1
    if E < 40:
        # At the preceding width every row has score at most pqt.
        q, p = P.q, P.p
        W = P.upper - 1
        best = max(q * i + p * ((W - P.a * i) // P.b) for i in range(p))
        assert best == p * q * P.t
    if E in (2, 3, 11, 37) or E > 1000:
        addresses(P, d, g, rng, stats)


def audit_mixed(k, d, g, delta, rng, stats):
    c = pow(g, -1, d)
    e = (c * g - 1) // d
    s, h = d + delta * c, g + delta * e
    t = k * d - g
    f = (k - 1) * (s + 1) - h
    u = 2 * d
    P = Plan(k, s, h, t, f * u + 1, (f + 1) * u + 1, f + 1, f)
    addresses(P, d, g, rng, stats)


def main():
    stats = Counter()
    rng = Random(5003)
    for E in range(2, 101):
        audit_family(E, rng, stats)
    audit_family(2**511 + 3, rng, stats)
    audit_family(2**1023 + 11, rng, stats)
    a, b = 3, 1
    for _ in range(17):
        a, b = 3 * a - b, a
    audit_mixed(3, a, b, 3, rng, stats)
    V = 2**255 + 1
    audit_mixed(V, V, 1, V**2, rng, stats)
    print("totals", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
