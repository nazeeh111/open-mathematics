"""Verify every binary input against the integral lag equations.

The displayed matrices are candidate row bases, with no assumption that
the original generators were saturated at 2. Verify equality of their
rational row spans and linear independence after reduction.
"""

from fractions import Fraction
from collections import Counter
from moments import BINARY, times, transpose, outer, dot
from planes import HERE

POWERS = {
    14: [
        [8, -5, 0, -5, 10, -4, 0, -4, 8],
        [-4, 2, 0, 2, -3, 1, 0, 1, -4],
        [-4, 2, 0, 3, -5, 2, 0, 2, -4],
    ],
    15: [
        [4, -2, -2, -2, 5, 1, -2, 1, 4],
        [0, 1, 0, 1, -2, -2, 0, -2, 0],
        [0, 0, 0, -1, 1, 1, 0, 1, 0],
    ],
    17: [
        [3, -1, -1, -1, 6, -2, -1, -2, 5],
        [-2, 4, -2, 4, -2, -1, -2, -1, 4],
        [-2, -2, 2, 0, -5, 0, 2, 5, -7],
    ],
    21: [
        [4, -1, 2, -1, 5, 0, 2, 0, 3],
        [-2, 2, -1, 2, -5, -1, -1, -1, -5],
        [-1, 0, 0, -1, 0, 0, -1, 1, 1],
    ],
    28: [
        [12, -4, -3, -4, 6, 2, -3, 2, 12],
        [-1, 0, -1, 0, 1, 0, -1, 0, -1],
        [-18, 6, 4, 6, -9, -3, 5, -3, -18],
    ],
    31: [
        [2, 0, 0, 0, 5, 1, 0, 1, 2],
        [0, -3, 0, -3, -2, -1, 0, -1, 0],
        [0, 2, 1, 1, 1, 0, -1, 1, 0],
    ],
    73: [
        [5, 1, 0, 1, 2, 0, 0, 0, 6],
        [0, -1, -1, -1, 0, -1, -1, -1, -2],
        [0, 0, 1, 1, 0, 0, 0, 1, 1],
    ],
    75: [
        [8, 3, 2, 3, 8, -1, 2, -1, 10],
        [1, 0, 1, 0, -1, -1, 1, -1, 0],
        [-4, -2, 0, -1, -4, 1, -2, 0, -5],
    ],
    76: [
        [10, -2, -1, -2, 8, -3, -1, -3, 8],
        [-3, 0, 1, 0, -4, 2, 1, 2, -5],
        [-2, 1, -1, 1, 0, -1, 0, 0, 1],
    ],
    81: [[8, -4, 2, -4, 8, -1, 2, -1, 10], [-4, 0, -1, 4, -4, 1, -1, 0, -5]],
}


def rankq(M):
    b = {}
    for row in M:
        a = list(map(Fraction, row))
        for k, w in b.items():
            if a[k]:
                a = [r - a[k] * s for r, s in zip(a, w)]
        if any(a):
            i = next(j for j, x in enumerate(a) if x)
            b[i] = [x / a[i] for x in a]
    return len(b)


def parity(u, v):
    return (u & v).bit_count() % 2


def bits(k):
    return tuple(k >> j & 1 for j in range(3))


def bil(u, B, v):
    return dot(u, times(B, v))


def verified_forms(t):
    # Return an integral basis of lag equations modulo 2.
    M = t["coeff"]
    if t["ix"] in POWERS:
        P = POWERS[t["ix"]]
    else:
        from math import gcd

        b = {}
        for m in M:
            v = list(m)
            for i, r in b.items():
                v = [r[i] * x - v[i] * y for x, y in zip(v, r)]
                d = gcd(*v) or 1
                v = [x // d for x in v]
            if any(v):
                d = gcd(*v)
                v = [x // d for x in v]
                i = next(i for i, x in enumerate(v) if x % 2)
                b[i] = v
        P = list(b.values())
    assert rankq(M) == rankq(M + P) == len(P)
    S = {(0,) * 9}
    for v in P:
        S.update([tuple((x + y) % 2 for x, y in zip(v, s)) for s in S])
    assert len(S) == 1 << len(P)
    t["powers"] = P
    return S


def multiplicity_weights(t, n, axes):
    def image(x):
        return sum(parity(x, u) << i for i, u in enumerate(axes))

    return tuple(sum(k * parity(image(x), h) for x, k in zip(t["masks"], n)) for h in range(1, 8))


def parity_test(t, S, n):
    # Sum all unordered pairs. A symmetric mod-2 form makes the total
    # independent of positions and signs.
    Q = t["Q"]
    for M in S:
        if transpose(M) != M:
            continue
        u = sum(a * (a - 1) // 2 * bil(v, M, v) for a, v in zip(n, Q))
        u += sum(n[i] * n[j] * bil(Q[i], M, Q[j]) for i in range(len(n)) for j in range(i))
        if u % 2:
            return False
    return True


def allows_product(S, a, b):
    return outer(bits(a), bits(b)) in S


def coefficient_group(t, S, mode, axes):
    # Apply the inverse binary coordinate change to each bilinear form.
    f = [sum(parity(a, u) << j for j, u in enumerate(axes)) for a in range(8)]
    assert sorted(f) == list(range(8))
    old = [bits(f.index(i)) for i in (1, 2, 4)]
    M = [tuple(bil(x, B, y) % 2 for x in old for y in old) for B in S]
    phase = (0, 0, 0, 0, 0, 1, 0, 1, 0) if mode else (0, 1, 0, 1, 0, 0, 0, 0, 0)
    assert phase in M
    w = [dot(bits(a), t["W"]) % 2 for a in axes]
    eq = set()
    for m in M:
        a, d, e, g, b, f, h, i, c = m
        r = bil(w, m, w) % 2
        if mode:
            assert (d, e) == (g, h)
            eq.add((b, f ^ i, c, d, e, a, r))
        else:
            assert (e, f) == (h, i)
            eq.add((c, 0, 0, e, f, a, r, d ^ g, b))
    assert len(eq) == 4
    return eq


def read_plan(line, C, groups):
    data = list(map(int, line.split()))
    ix, u, k, mode, n = data[:5]
    assert ix in BINARY and mode in (0, 1)
    t = C[ix]
    size = 7 if mode else 9
    p = 5 + 2 * size
    A, B = tuple(data[5 : 5 + size]), tuple(data[5 + size : p])
    axes = tuple(data[p : p + 3])
    assert len(data) == p + 3 + 7 * n and axes[0] == u
    eq = coefficient_group(t, groups[ix], mode, axes)
    assert A != B and A in eq and B in eq and any(A) and any(B)
    V = [tuple(data[j : j + 7]) for j in range(p + 3, len(data), 7)]
    assert all(min(w[0], 37 - w[0]) == k and 0 < w[1] < 37 for w in V)
    assert 1 <= k <= 8
    if ix == 17:
        assert not mode and B == (0, 0, 0, 0, 0, 1, 1, 1, 1)
    if ix == 31:
        assert mode and (1, 0, 0, 1, 0, 0, 1) in eq and (1, 1, 0, 1, 1, 0, 0) in eq
    return ix, axes, V


def binary(C, groups):
    todo = {(i, n) for i in BINARY for n in C[i]["multiplicities"]}
    rows = (HERE / "binary.in").read_bytes().splitlines(keepends=True)
    assert len(rows) == 31
    for line in rows:
        ix, axes, V = read_plan(line, C, groups)
        covered = {
            (ix, n) for n in C[ix]["multiplicities"] if multiplicity_weights(C[ix], n, axes) in V
        }
        assert set(V) == {multiplicity_weights(C[ix], n, axes) for _, n in covered}
        todo -= covered
    assert not todo
    return rows


def reflections(C, groups):
    t = C[11]
    assert t["W"] == (0, -2, 7)
    assert (2, 0, 0, 0, 10, 7, 0, 7, 10) in [
        tuple(x + y for x, y in zip(v, transpose(v))) for v in t["coeff"]
    ]
    for u, k in zip(t["Q"], t["rho"]):
        a, b, c = u
        assert b * c == 0 and max(abs(a), abs(b), abs(c)) == 1 and k
        assert tuple((1 if k > 0 else -1) * x for x in t["Q"][abs(k) - 1]) == (-a, b, c)
    assert {
        sum((abs(y) + abs(z)) * w for (x, y, z), w in zip(t["Q"], n)) for n in t["multiplicities"]
    } == {27, 29, 31, 33}
    for i in (18, 19, 14, 15):
        t = C[i]
        U, V = {18: (4, 4), 19: (4, 4), 14: (2, 3), 15: (1, 2)}[i]
        assert allows_product(groups[i], U, V)
        assert dot(t["W"], bits(U)) % 2 == dot(t["W"], bits(V)) % 2 == 1
        # For U,V, reversal does not change membership. For cases 14,15
        # the third mask Z records orientation in U minus V, and the
        # remaining label on the complement. Use Z=third bit XOR V for 14.
        for n in t["multiplicities"]:
            cnt = Counter()

            def decode(k):
                a = t["masks"][k]
                x, y = parity(a, U), parity(a, V)
                z = parity(a, 4) ^ (y if i == 14 else 0)
                return x, y, z

            for j, m in enumerate(n):
                if m:
                    x, y, z = decode(j)
                    h = t["rho"][j]
                    assert h and y <= x
                    a, b, c = decode(abs(h) - 1)
                    assert (x, y) == (a, b)
                    if i in (14, 15):
                        assert (not y or not z) and z ^ c == x - y
                    cnt[x, y, z] += m
            a = sum(x * m for (x, y, z), m in cnt.items())
            b = sum(y * m for (x, y, z), m in cnt.items())
            if i in (18, 19):
                assert a in (33, 37)
            else:
                c = (a - b) // 2
                d = cnt[0, 0, 1]
                assert b in (19, 27) and a == b + 2 * c and c % 2
                assert d % 2 == 0 and 4 * d == 167 - 5 * b - 8 * c
    t = C[20]
    assert not any(parity_test(t, groups[20], n) for n in t["multiplicities"])


def rational(C, groups):
    # Convert case 80 to the coordinates of 81.
    rot = lambda u: (u[2] - u[0], u[2], -u[1])
    a, b = C[80], C[81]
    assert rot(a["W"]) == b["W"]
    assert set(b["multiplicities"]) == {(x, w, z, y) for x, y, z, w in a["multiplicities"]}
    assert set(b["Q"]) | {tuple(-x for x in q) for q in b["Q"]} == {
        tuple(s * x for x in rot(q)) for q in a["Q"] for s in (1, -1)
    }
    basis = [bits(i) for i in (1, 2, 4)]
    T = [[bil(rot(x), M, rot(y)) for x in basis for y in basis] for M in b["coeff"]]
    assert rankq(T + a["coeff"]) == rankq(a["coeff"]) == rankq(T) == 2
    assert b["W"] == (-3, -4, 5)
    assert b["Q"] == [(1, 0, 0), (0, 1, 0), (-1, -1, 0), (0, 0, 1)]
    assert (0, 0, 1, 0, 0, 1, 1, 0, 1) in groups[81]
    for x, y, z, w in b["multiplicities"]:
        assert (w, x + y + z) in ((23, 13), (27, 8))
    for j in (82, 83):
        t = C[j]
        assert t["W"] == ((-6, 1, -3) if j == 82 else (-6, -1, -4))
        assert t["Q"] == [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, -1, -1)]
        M = [[8, 1, -2, 1, 10, -5, -2, -5, 10], [0, -1, 0, 1, 0, -5, 0, 5, 0]]
        assert rankq(M + t["coeff"]) == rankq(t["coeff"]) == rankq(M) == 2
        assert all(x == 8 and y + z + v == 27 for x, y, z, v in t["multiplicities"])
    return "".join(" ".join(map(str, n)) + "\n" for n in b["multiplicities"]).encode()


def validate(C):
    groups = {i: verified_forms(v) for i, v in C.items()}
    reflections(C, groups)
    A = rational(C, groups)
    L = binary(C, groups)
    print("verified reflection, rational and binary reductions", len(L))
    return A, L
