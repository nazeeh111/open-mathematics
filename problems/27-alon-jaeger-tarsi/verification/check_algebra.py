"""Independent mod-five calculations for the final Wang--Yang lift.
Run with Python 3, standard library only. Polynomials use exponent tuples.
"""

from collections import Counter
from itertools import product


def plus(A, B, c=1):
    """In-place A += c B in F_5."""
    for k, v in B.items():
        w = (A.get(k, 0) + c * v) % 5
        if w:
            A[k] = w
        elif k in A:
            del A[k]
    return A


def times(A, B):
    C = {}
    for a, x in A.items():
        for b, y in B.items():
            u = tuple(i + j for i, j in zip(a, b))
            C[u] = (C.get(u, 0) + x * y) % 5
    return {u: x for u, x in C.items() if x}


def linear(v):
    return {
        tuple(int(j == i) for j in range(len(v))): x % 5
        for i, x in enumerate(v)
        if x % 5
    }


def monpowers(v, high=3):
    out = [{(0,) * len(v): 1}]
    for _ in range(high):
        out.append(times(linear(v), out[-1]))
    return out


def pivot_basis(vectors):
    """Return a basis of original vectors using column reduction over F5."""
    chosen, pivots = [], {}
    for vector in vectors:
        col = dict(vector)
        while col:
            k = max(col)
            if k in pivots:
                plus(col, pivots[k], -col[k])
            else:
                pivots[k] = plus({}, col, pow(col[k], -1, 5))
                chosen.append(vector)
                break
    return chosen


def paramtest():
    parts = [[u for u in product(range(4), repeat=3) if sum(u) == j] for j in range(11)]

    def ell(u):
        return {
            tuple(r + int(i == j) for j, r in enumerate(u)): 1
            for i, x in enumerate(u)
            if x < 3
        }

    data = []
    for m in range(10):
        images = [ell(u) for u in parts[m]]
        r = len(pivot_basis(images))
        data.append((len(parts[m]), r, len(parts[m]) - r, len(parts[m + 1]) - r))
        if m == 4:
            st, ts = (0, 3, 2), (0, 2, 3)
            assert len(pivot_basis(images + [{st: 1}])) == r + 1
            assert len(pivot_basis(images + [{st: 1, ts: 4}])) == r
            assert len(parts[m + 1]) - r == 1
    print("A_m dimension, rank(ell), nullity(ell), next quotient dimension", data)


def wedge(mask, index):
    if mask & (1 << index):
        return 0, 0
    sign = (-1) ** ((mask & ((1 << index) - 1)).bit_count())
    return mask | (1 << index), sign


def form(A, mask):
    return {(e, mask): x for e, x in A.items()}


def deriv(A):
    out = Counter()
    for (e, mask), v in A.items():
        for j, t in enumerate(e):
            nmask, sign = wedge(mask, j)
            if sign and t:
                a = list(e)
                a[j] -= 1
                out[tuple(a), nmask] += sign * t * v
    return {k: v % 5 for k, v in out.items() if v % 5}


def ext(v, A):
    out = Counter()
    for (e, mask), a in A.items():
        for i, x in enumerate(v):
            z, s = wedge(mask, i)
            if s and x:
                out[e, z] += s * x * a
    return {k: v % 5 for k, v in out.items() if v % 5}


def multiply_form(f, A):
    acc = Counter()
    for a, x in f.items():
        for (b, mask), y in A.items():
            c = tuple(i + j for i, j in zip(a, b))
            acc[c, mask] += x * y
    return {k: v % 5 for k, v in acc.items() if v % 5}


def conversion():
    # Relative positions modulo GL(H), including degenerate directions for extra tests.
    x, a, b, zero = (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 0)
    pairs = [(a, b), (a, zero), (zero, a), (zero, zero)] + [
        (a, (0, r, 0)) for r in range(1, 5)
    ]
    # Asymmetric nonconstant H coefficients, including a fifth power.
    h = {(0, 2, 1): 1, (0, 1, 3): 4, (0, 5, 0): 3, (0, 0, 0): 2}
    checked = 0
    for p, q in pairs:
        xp = tuple(i + j for i, j in zip(x, p))
        xq = tuple(i + j for i, j in zip(x, q))
        convert = {}
        for abc in product(range(4), repeat=3):
            f = {(0, 0, 0): 1}
            for u, r in zip((x, xp, xq), abc):
                # Compute falling factorial independently of any differential.
                c = (1, 3, 6, 6)[r]
                f = times(f, plus({}, monpowers(u)[3 - r], c))
            convert[abc] = f
        assert convert[(3, 3, 3)] == {(0, 0, 0): 1}
        assert convert[(0, 0, 0)][(9, 0, 0)] == 1
        assert all(max(e[0] for e in f) <= 9 - sum(u) for u, f in convert.items())
        for abc, poly in convert.items():
            for mask in range(8):
                alpha = form(h, mask)
                left = deriv(multiply_form(poly, alpha))
                right = multiply_form(poly, deriv(alpha))
                # M(ell dx wedge alpha + tau wedge alpha)
                for j in range(3):
                    nxt = tuple(i + int(k == j) for k, i in enumerate(abc))
                    f = convert.get(nxt, {})
                    plus(right, multiply_form(f, ext(x, alpha)))
                    if j:
                        plus(right, multiply_form(f, ext((p, q)[j - 1], alpha)))
                assert left == right, (p, q, abc, mask, left, right)
                checked += 1
    print(
        "conversion and exterior signs:",
        checked,
        "basis checks in",
        len(pairs),
        "positions",
    )


def small_rank(columns):
    return len(pivot_basis(linear(v) for v in columns))


def central_expansion():
    x, a, b, c, zero = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (0,) * 4
    L = (a, b, c, (0, 1, 1, 1))
    tested = 0
    # All nonzero P in H and all distinguishable patterns of spare L labels.
    # A spare position means at least one unused occurrence of that label.
    for P0 in product(range(5), repeat=3):
        P = (0,) + P0
        if P == zero:
            continue
        y = tuple(i + j for i, j in zip(x, P))
        for z in (x, y, (1, 2, 3, 4)):
            for mask in range(1 << len(L)):
                spare = [v for i, v in enumerate(L) if mask & (1 << i)]
                # Rank only depends on which labels are still present.
                H = (small_rank(spare + [P]), small_rank(spare))
                seen = {}
                for r in range(4):
                    if H[r == 3] < 3:
                        continue
                    for count_x in range(r + 1):
                        count_y = r - count_x
                        key = (count_x < 3, count_y < 3)
                        if key not in seen:
                            unused = spare + [x] * key[0] + [y] * key[1] + [z]
                            seen[key] = small_rank(unused)
                        assert seen[key] == 4, (P, z, mask, r, count_x)
                        tested += 1
    print(
        "spare-label rank after P=y-x expansion:", tested, "eligible monomial patterns"
    )


if __name__ == "__main__":
    paramtest()
    conversion()
    central_expansion()
