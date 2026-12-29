"""Independent geometric and path verification. No numeric tolerances."""

from itertools import combinations, chain
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
import geometry as g
from orders import lifted, optimum


def determinant(A, B, C, D):
    # Expand differences after clearing denominators separately.
    x, y, z = [tuple(A[0] * p[i] - p[0] * A[i] for i in (1, 2, 3)) for p in (B, C, D)]
    num = sum(
        x[i] * (y[(i + 1) % 3] * z[(i + 2) % 3] - y[(i + 2) % 3] * z[(i + 1) % 3])
        for i in range(3)
    )
    val, rem = divmod(num, A[0] ** 2)
    assert not rem
    return val


def oracle(P):
    @lru_cache(None)
    def D(t):
        assert len(t) == 4 and tuple(sorted(t)) == t
        v = determinant(*(P[i] for i in t))
        assert v and v == g.det(P, t)
        return v

    def side(f, i):
        return (-1) ** sum(x > i for x in f) * D(tuple(sorted(f + (i,))))

    return D, side


def support(P, F, D, side, n):
    assert all(p[0] > 0 for p in P)
    assert len(F) == 2 * n - 4
    assert set(chain(*F)) == set(range(n))
    assert set(Counter(e for f in F for e in combinations(f, 2)).values()) == {2}
    sign = {}
    for f in F:
        (s,) = {side(f, i) > 0 for i in range(n) if i not in f}
        sign[f] = 1 if s else -1
    return sign


def incidence(D, T, B):
    assert len(T) == len(set(T))
    seen = defaultdict(list)
    for t in T:
        assert tuple(sorted(set(t))) == t and len(t) == 4
        s = 1 if D(t) > 0 else -1
        for j in range(4):
            f = t[:j] + t[j + 1 :]
            seen[f].append((-1) ** (3 - j) * s)
    assert {f: v[0] for f, v in seen.items() if len(v) == 1} == B
    assert all(len(v) == 1 or sorted(v) == [-1, 1] for v in seen.values())
    return seen


def check_path(P, D, T, B, words, heavy=False):
    assert words and all(words)
    assert Counter(chain(*words)) == Counter(T)
    assert all(len(set(c) & set(d)) == 3 for w in words for c, d in zip(w, w[1:]))
    F = incidence(D, T, B)
    if heavy:

        def volume(t):
            v = abs(D(tuple(sorted(t))))
            for i in t:
                v = Fraction(v, P[i][0])
            return v

        assert sum(volume(t) for t in T) == sum(
            volume(f + (0,)) for f in B if 0 not in f
        )
        for t, u in combinations(T, 2):
            A = set(t)
            C = set(u)
            I = A & C
            ok = False
            for q in combinations((A | C) - I, 3 - len(I)):
                plane = tuple(sorted(I | set(q)))
                signs = {
                    (-1) ** sum(w > i for w in plane) * D(tuple(sorted(plane + (i,))))
                    > 0
                    for i in A - set(plane)
                }
                signs.update(
                    (-1) ** sum(w > i for w in plane) * D(tuple(sorted(plane + (i,))))
                    < 0
                    for i in C - set(plane)
                )
                if len(signs) == 1:
                    # General position yields an ordinary supporting plane
                    # through at most three points. Tilt away the extras.
                    ok = True
                    break
            assert ok
    return F


def verify_piece():
    P = g.piece
    Q = {g.key(*f) for f in g.FACE}
    D, S = oracle(P)
    support(P, Q | {(0, 1, 2), (0, 1, 3), (0, 2, 3)}, D, S, 8)
    for F in Q:
        assert len({S(F, i) > 0 for i in range(8) if i not in F}) == 1
    assert all(D(t) for t in combinations(range(8), 4))
    for i, (p, q) in enumerate(((4, 5), (4, 6), (5, 6)), 1):
        t = g.det(P, (p, q, i, 7))
        w = [r for r in range(8) if r not in (i, 7, p, q)]
        assert all(
            t * g.det(P, (p, q, i, r)) < 0 and t * g.det(P, (p, q, r, 7)) < 0 for r in w
        )
    for t, c in ((4, 3), (5, 2), (6, 1)):
        for h, j in {
            (4, 3): [(1, 5), (2, 6)],
            (5, 2): [(1, 4), (3, 6)],
            (6, 1): [(2, 4), (3, 5)],
        }[t, c]:
            V = sorted((t, c, h, j, 0))
            coef = {
                v: (-1) ** i * D(tuple(V[:i] + V[i + 1 :])) for i, v in enumerate(V)
            }
            assert all(coef[u] * coef[v] < 0 for u in (t, c, h) for v in (0, j))
    print(
        "Seven-point disk, eight-point extension, wedge tests and all six crossings passed."
    )


def local_signs(P, G):
    for W in G:
        sub = [None] + [P[i] for i in W[1:]]
        o = g.det(sub, (1, 2, 3, 4)) * g.det(g.piece, (1, 2, 3, 4))
        assert all(
            o * g.det(sub, t) * g.det(g.piece, t) > 0
            for t in combinations(range(1, 8), 4)
        )
        for i in set(range(len(P))) - set(W):
            sub[0] = P[i]
            assert all(
                o * g.det(sub, (0,) + f) * g.det(g.piece, (0,) + f) > 0
                for f in combinations(range(1, 8), 3)
            )


def verify_strip(k):
    P, T, U, G, M, L, K, s = g.family(k, False)
    D, side = oracle(P)
    n = 5 * k + 4
    assert len(P) == 9 * k + 3 and len(M) == 4 * k - 1
    B = support(P, U, D, side, len(P))
    old = support(P, T, D, side, n)
    local_signs(P[:n], G)
    assert g.extra_signs(P, G, M, L)
    done = set()
    for r in range(k + 1):
        for d in range(k + 1):
            W, S, H = lifted(k, G, L, K, r, d)
            assert len(W) == optimum(k, r, d)
            cells = list(chain(*W))
            assert len(S) >= r and len(H) <= d and all(v[0] == "in" for v in H)
            assert {i for i, t in K.items() if not set(t) <= set(cells)} == H
            test = (len(H), len(S))
            if test in done:
                continue
            done.add(test)
            seen = check_path(P, D, cells, B, W, k == 4)
            assert {g.key(*x[1:4]) for x in G if g.key(*x[1:4]) in seen} == S
            if not H:
                restricted = sorted(set(cells) - set(chain(*K.values())))
                incidence(D, restricted, old)
    if k == 4:
        for bad in (W[:-1], [[*W[0][:-1]], *W[1:]], [[W[0][0], *W[0]], *W[1:]]):
            try:
                check_path(P, D, cells, B, bad)
            except AssertionError:
                continue
            raise AssertionError("Corrupt certificate accepted")
    print(
        "Strip",
        k,
        "groups",
        len(P),
        "vertices",
        len(done),
        "distinct budgets",
        s[:2],
        flush=True,
    )


if __name__ == "__main__":
    verify_piece()
    for k in (4, 6, 8):
        verify_strip(k)
