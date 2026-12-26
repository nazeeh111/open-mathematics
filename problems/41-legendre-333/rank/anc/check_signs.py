"""Independent local differences and reduced row echelon form modulo two.

For a pair of directions at one residue, use a swap and a negation at that
position. This checker does not split them into independently signed atoms.
"""

from itertools import combinations, product
from planes import code, mat, dot, cross
from residues import bil


def solve_system(n, equations):
    A = list(equations)
    k = 0
    piv = {}
    for j in range(n):
        h = next((i for i in range(k, len(A)) if A[i] >> j & 1), None)
        if h is None:
            continue
        A[h], A[k] = A[k], A[h]
        for i in range(len(A)):
            if i != k and A[i] >> j & 1:
                A[i] ^= A[k]
        piv[j] = k
        k += 1
    if any(A[k:]):
        return
    free = [i for i in range(n) if i not in piv]
    assert len(free) <= 16
    for bits in product((0, 1), repeat=len(free)):
        m = (1 << n) + sum(a << i for i, a in zip(free, bits))
        u = m + sum(1 << i for i, j in piv.items() if (m & A[j]).bit_count() % 2)
        assert all((u & a).bit_count() % 2 == 0 for a in equations)
        yield u


def signed_column(t, q):
    if not any(q):
        return (0,) * 12
    if q in t["Q"]:
        return code(t["labels"][t["Q"].index(q)])
    y = tuple(-x for x in q)
    return tuple(-x for x in code(t["labels"][t["Q"].index(y)]))


def check(t, rev, labels):
    x, y, z = labels
    options = []
    for i in range(37):
        val = ((x >> i) & 1) + 2 * ((y >> i) & 1) + 4 * ((z >> i) & 1)
        d = [v for a, v in zip(t["masks"], t["Q"]) if rev[a] == val]
        if not val:
            assert not d
            d = [(0, 0, 0)]
        assert 1 <= len(d) <= 2
        options.append(d)
    X = [o[0] for o in options]
    variables = []
    for i, w in enumerate(options):
        if any(w[0]):
            variables.append((i, False, tuple(-x for x in w[0])))
        if len(w) > 1:
            assert all((x - y) % 2 == 0 for x, y in zip(*w))
            variables.append((i, True, tuple((x - y) // 2 for y, x in zip(*w))))
    n = len(variables)

    def row(c, e):
        assert c % 2 == 0
        return sum((a % 2) << j for j, a in enumerate(e)) + ((c // 2 % 2) << n)

    eq = [
        row(sum(u[k] for u in X) - s, [d[k] for i, v, d in variables]) for k, s in enumerate(t["W"])
    ]
    for B in t["powers"]:
        # At a nonzero lag a position appears in two distinct ordered
        # pairs. The first difference of each bilinear term is exact.
        T = {
            (u, v): bil(u, B, v)
            for u in set(X) | {a[2] for a in variables}
            for v in set(X) | {a[2] for a in variables}
        }
        for lag in range(1, 19):
            c = sum(T[a, b] for a, b in zip(X, X[lag:] + X[:lag]))
            eq.append(
                row(c, [T[d, X[(i + lag) % 37]] + T[X[i - lag], d] for i, sw, d in variables])
            )
    k = 0
    for word in solve_system(n, eq):
        k += 1
        at = [0] * 37
        sg = [1] * 37
        for j, (i, sw, d) in enumerate(variables):
            if word >> j & 1:
                if sw:
                    at[i] = 1
                else:
                    sg[i] = -1
        L = [tuple(s * a for a in v[h]) for v, h, s in zip(options, at, sg)]
        if tuple(map(sum, zip(*L))) != t["W"]:
            continue
        if not any(dot(a, cross(b, c)) for a, b, c in combinations(set(L), 3)):
            continue
        columns = [signed_column(t, u) for u in L]
        pairs = {(a, b): mat(a, b) for a in set(columns) for b in set(columns)}
        for lag in range(37):
            r = tuple(
                map(
                    sum, zip(*(pairs[a, b] for a, b in zip(columns, columns[lag:] + columns[:lag])))
                )
            )
            if r != ((167 if lag == 0 else 0), 0, 0, 0, 0, 0):
                break
        else:
            raise ValueError(("harmonic solution", t["ix"], L))
    assert k & (k - 1) == 0
    return k.bit_length() - 1
