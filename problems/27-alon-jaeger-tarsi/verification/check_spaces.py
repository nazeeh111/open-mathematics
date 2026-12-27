"""Exact checks of central polynomial spaces and coefficient maps."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product

# All vectors, polynomials and forms are sparse dictionaries over F_5. A form
# key is (exponent tuple, exterior mask) with the wedge in ascending order.
log = Counter()


def add(x, y, c=1):
    for k, a in y.items():
        b = (x.get(k, 0) + c * a) % 5
        if b:
            x[k] = b
        else:
            x.pop(k, None)
    return x


def scale(x, a):
    return add({}, x, a)


def reduce_by(x, rows):
    x = x.copy()
    while x and (k := max(x)) in rows:
        add(x, rows[k], -x[k])
    return x


def insert(rows, x):
    x = reduce_by(x, rows)
    if x:
        k = max(x)
        rows[k] = scale(x, pow(x[k], -1, 5))
        return True
    return False


def basis(xs):
    rows = {}
    for x in xs:
        insert(rows, x)
    return rows


@cache
def units(r):
    return tuple(tuple(int(i == j) for j in range(r)) for i in range(r))


@cache
def projective(r):
    return tuple(
        h for h in product(range(5), repeat=r) if next((x for x in h if x), 0) == 1
    )


@cache
def rank(vectors):
    return len(basis({i: x for i, x in enumerate(v) if x} for v in vectors))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y)) % 5


def shift(a, i, x):
    return a[:i] + (a[i] + x,) + a[i + 1 :]


def sign(mask, i):
    return -1 if (mask & ((1 << i) - 1)).bit_count() % 2 else 1


def mul(f, u):
    g = Counter()
    for (a, b), c in f.items():
        for i, x in enumerate(u):
            if x:
                g[shift(a, i, 1), b] += c * x
    return scale(g, 1)


def wedge(f, u):
    g = Counter()
    for (a, b), c in f.items():
        for i, x in enumerate(u):
            if x and not b >> i & 1:
                g[a, b | 1 << i] += c * x * sign(b, i)
    return scale(g, 1)


def D(f, omit=-1):
    g = Counter()
    for (a, b), c in f.items():
        for i, x in enumerate(a):
            if x and i != omit and not b >> i & 1:
                g[shift(a, i, -1), b | 1 << i] += c * x * sign(b, i)
    return scale(g, 1)


def euler(f):
    g = Counter()
    for (a, b), c in f.items():
        for i in range(len(a)):
            if b >> i & 1:
                g[shift(a, i, 1), b ^ (1 << i)] += c * sign(b, i)
    return scale(g, 1)


# This construction does not use any transverse degree test.
def central(r, M):
    result = [{} for _ in range(max(1, len(M) - r + 1))]
    labels = tuple(Counter(M).items())

    def visit(i, degree, f, left):
        if i == len(labels):
            if rank(left) == r:
                insert(result[degree], f)
            return
        u, n = labels[i]
        for k in range(n + 1):
            visit(i + 1, degree + k, f, left + ((u,) if k < n else ()))
            if k < n:
                f = mul(f, u)

    visit(0, 0, {((0,) * r, 0): 1}, ())
    return result


def get(P, d):
    return P[d] if 0 <= d < len(P) else {}


def cochains(r, P, j, w, relative=False):
    if 0 <= j <= r - relative:
        for b in range(1 << (r - relative)):
            if b.bit_count() == j:
                for f in get(P, w - j).values():
                    yield {(a, b): c for (a, _), c in f.items()}


def cohom(r, P, j, w, relative=False):
    omit = r - 1 if relative else -1
    images = {}
    cycles = []
    for f in cochains(r, P, j, w, relative):
        g = D(f, omit)
        while g and (k := max(g)) in images:
            x, y = images[k]
            m = -g[k]
            add(g, x, m)
            add(f, y, m)
        if g:
            k = max(g)
            m = pow(g[k], -1, 5)
            images[k] = scale(g, m), scale(f, m)
        else:
            assert not D(f, omit)
            cycles.append(f)
    B = basis(D(f, omit) for f in cochains(r, P, j - 1, w, relative))
    U = dict(B)
    A = [z for z in cycles if insert(U, z)]
    assert len(U) == len(cycles)
    return B, A


def sparse_data(r, E):
    subsets = [S for n in range(len(E) + 1) for S in combinations(E, n)]
    g = max(len(S) - 2 * rank(S) for S in subsets)
    T = tuple({x for S in subsets if len(S) == 2 * rank(S) for x in S})
    return 2 * r - len(E) + g, g == 0, T


# For h with h[k]=1, coordinates relative to ker h and e_k are
# (v excluding slot k, h(v)). The inverse inclusion uses u_j=e_j-h_j e_k.
def inside(v, h):
    k = h.index(1)
    return v[:k] + v[k + 1 :]


def liftcols(h):
    k = h.index(1)
    return tuple(
        tuple((-h[j]) % 5 if l == k else int(j == l) for l in range(len(h)))
        for j in range(len(h))
        if j != k
    )


def restrict(M, h):
    return tuple(inside(v, h) for v in M if not dot(v, h))


def splitcols(h):
    return tuple(inside(v, h) + (dot(v, h),) for v in units(len(h)))


@cache
def transform_monomial(a, b, columns, target):
    f = {((0,) * target, 0): 1}
    for i, x in enumerate(a):
        for _ in range(x):
            f = mul(f, columns[i])
    for i in reversed(range(len(a))):
        if b >> i & 1:
            f = wedge(f, columns[i])
    return f


def transform(f, columns, target):
    g = {}
    for (a, b), c in f.items():
        add(g, transform_monomial(a, b, columns, target), c)
    return g


@cache
def monomials(r, d):
    if r == 0:
        return ((),) if d == 0 else ()
    return tuple((i,) + b for i in range(d + 1) for b in monomials(r - 1, d - i))


@cache
def constraints(h, d, m):
    if m > d:
        return ()
    rows = {}
    cols = splitcols(h)
    for a in monomials(len(h), d):
        for (x, _), b in transform_monomial(a, 0, cols, len(h)).items():
            if x[-1] >= m:
                rows.setdefault(x, {})[a, 0] = b
    return tuple(rows.values())


def check_scalar(r, M, P):
    # Compute the nullity of every collection of hyperplane conditions
    # in the homogeneous ambient space, plus direct containment.
    for d in range(len(M) + 2):
        rows = basis(
            y
            for h in projective(r)
            for y in constraints(h, d, len(M) - len(restrict(M, h)))
        )
        assert len(rows) + len(get(P, d)) == len(monomials(r, d))
        for f in get(P, d).values():
            assert all(
                sum(x * f.get(k, 0) for k, x in row.items()) % 5 == 0
                for row in rows.values()
            )
        log["scalar spaces"] += 1


def coefficient(f, h, m):
    g = transform(f, splitcols(h), len(h))
    return {(a[:-1], b): c for (a, b), c in g.items() if a[-1] == m}


def check_copy(r, M, v, P, Pv, chains=False):
    targets = []
    for h in projective(r):
        if dot(h, v):
            N = restrict(M, h)
            targets.append((h, len(M) - len(N), central(r - 1, N)))
    for d in range(len(M) + 2):
        image = {}
        for f in get(Pv, d).values():
            y = {}
            for h, m, A in targets:
                t = coefficient(f, h, m)
                assert not reduce_by(t, get(A, d - m))
                y.update({(h, k): c for k, c in t.items()})
            insert(image, y)
        for f in get(P, d).values():
            assert not reduce_by(f, get(Pv, d))
            assert all(not coefficient(f, h, m) for h, m, A in targets)
        assert len(image) == sum(len(get(A, d - m)) for h, m, A in targets)
        assert len(image) + len(get(P, d)) == len(get(Pv, d))
        log["copy maps"] += 1
    if not chains:
        return
    for h, m, A in targets:
        # For this check v is the last coordinate vector, and h(v) != 0.
        # Relative coefficients can be obtained in the adapted basis by
        # replacing dT by the image determined by dv=0.
        assert v == units(r)[-1]
        coords = inside(v, h)
        last = tuple((-u * pow(dot(h, v), -1, 5)) % 5 for u in coords)

        def relative(f, last=last):
            g = {}
            for (a, b), c in f.items():
                term = {(a, b & ((1 << (r - 1)) - 1)): c}
                if b >> (r - 1):
                    term = scale(wedge(term, last), (-1) ** (b.bit_count() - 1))
                add(g, term)
            return g

        for d in range(len(Pv)):
            for j in range(r + 1):
                for f in cochains(r, Pv, j, d + j):
                    t = coefficient(f, h, m)
                    assert coefficient(D(f), h, m) == D(t)
                    log["ordinary chain rows"] += 1
                    if all(not b >> (r - 1) for a, b in f):
                        assert relative(coefficient(D(f, r - 1), h, m)) == D(
                            relative(t)
                        )
                        log["relative chain rows"] += 1


def check_saturation(r, M, W):
    v = units(r)[-1]
    projected = tuple(u[:-1] for u in M if any(u[:-1]))
    A = central(r - 1, projected)
    P = central(r, M + (v,) * (W + 1))
    for d in range(W + 1):
        want = basis(
            {(a + (i,), b): c for (a, b), c in f.items()}
            for i in range(d + 1)
            for f in get(A, d - i).values()
        )
        assert len(want) == len(get(P, d))
        assert all(not reduce_by(x, want) for x in get(P, d).values())
        log["saturated scalar spaces"] += 1
    H = {(j, w): len(cohom(r - 1, A, j, w)[1]) for w in range(W + 1) for j in range(r)}
    for w in range(W + 1):
        for j in range(r + 1):
            ordinary = H.get((j, w), 0)
            for u in range(5, w + 1, 5):
                ordinary += H.get((j, w - u), 0) + H.get((j - 1, w - u), 0)
            relative = sum(H.get((j, w - u), 0) for u in range(w + 1))
            assert len(cohom(r, P, j, w)[1]) == ordinary
            assert len(cohom(r, P, j, w, True)[1]) == relative
            log["saturated group pairs"] += 1


def check_wedge(r, T, A, B, directions):
    for p in directions:
        if rank(T + (p,)) == rank(T):
            continue
        # If dP wedge a is in the span of dP wedge B, a cohomologous
        # representative maps to zero. This tests the exact quantifiers.
        U = basis(wedge(b, p) for b in B.values())
        for a in A:
            wp = wedge(a, p)
            assert not reduce_by(wp, U)
            log["wedge class-direction pairs"] += 1
            log["wedge corrections needed"] += bool(wp)


def check_next(r, E, d, P, i, W):
    B, A = cohom(r, P, i, W + 1)
    S = dict(B)
    target = basis(cochains(r, P, i, W + 1))
    for h in projective(r):
        outside = tuple(x for x in E if dot(x, h))
        assert len(outside) >= 2
        if len(outside) != 2:
            continue
        N = restrict(E, h)
        assert sparse_data(r - 1, N)[:2] == (d, True)
        C, Z = cohom(r - 1, central(r - 1, N * 3), i - 1, W - 5)
        if Z:
            assert rank(N) == r - 1 and 10 * (i - 1) - 2 * (W - 5) == 5 * d
        for exact, forms in ((True, C.values()), (False, Z)):
            for eta in forms:
                f = transform(eta, liftcols(h), r)
                for u in outside * 3:
                    f = mul(f, u)
                y = D(f)
                assert not D(y) and not reduce_by(y, target)
                if exact:
                    assert not reduce_by(y, B)
                    log["inside boundary images"] += 1
                else:
                    log["independent generator images"] += insert(S, y)
    assert len(S) == len(A) + len(B) and all(not reduce_by(a, S) for a in A)
    log["next-weight groups"] += 1
    log["nonzero next-weight groups"] += bool(A)
    return len(A)


def check_groups(r, E, select=None, directions=None):
    d, sparse, T = sparse_data(r, E)
    P = central(r, E * 3)
    if select is None:
        select = product(range(r + 1), range(3 * len(E) + 1))
    for i, w in select:
        B, A = cohom(r, P, i, w)
        log["groups checked"] += 1
        if not A:
            continue
        assert 10 * i - 2 * w <= 5 * d
        if any(rank(E[:l] + E[l + 1 :]) < r for l in range(len(E))):
            assert 10 * i - 2 * w <= 5 * d - 1
        for a in A:
            assert not D(a) and D(euler(a)) == scale(a, w)
            log["nonzero basis classes"] += 1
        if sparse and 10 * i - 2 * w == 5 * d:
            assert w % 5 == 0
            check_wedge(r, T, A, B, projective(r) if directions is None else directions)
            next_dim = check_next(r, E, d, P, i, w)
            if r >= 3:
                print(
                    f"r={r} i={i} W={w} dim B={len(B)} dim H={len(A)} "
                    f"dim H(W+1)={next_dim}",
                    flush=True,
                )


def check_euler_plane(E):
    # For rank two, all top cochains are cycles. Below weight 10 the
    # correction must yield a central primitive, and at 11 only Q=2 can
    # survive. Solve the exact terms explicitly in the one-dimensional K.
    P = central(2, E * 3)
    for w in (6, 7, 8, 9, 11):
        primitives = basis(cochains(2, P, 1, w))
        for a in cochains(2, P, 2, w):
            b = scale(euler(a), pow(w, -1, 5))
            assert D(b) == a
            rest = a.copy()
            for h in projective(2):
                out = tuple(x for x in E if dot(x, h))
                m = 3 * len(out)
                t = coefficient(b, h, m)
                if not t:
                    continue
                N = restrict(E, h)
                Q = central(1, N * 3)
                assert not D(t) and not reduce_by(t, basis(cochains(1, Q, 1, w - m)))
                if (w, m) == (11, 6):
                    z = t
                    log["surviving Euler terms"] += 1
                else:
                    z = {
                        ((k + 1,), 0): c * pow(k + 1, -1, 5) % 5
                        for ((k,), mask), c in t.items()
                    }
                    assert D(z) == t and not reduce_by(z, get(Q, w - m))
                    log["exact Euler corrections"] += 1
                    log["exact corrections Q=3"] += m == 9
                f = transform(z, liftcols(h), 2)
                for u in out * 3:
                    f = scale(mul(f, u), pow(dot(u, h), -1, 5))
                if (w, m) == (11, 6):
                    add(rest, D(f), -1)
                else:
                    f = D(f)
                assert coefficient(f, h, m) == t
                for g in projective(2):
                    if g != h:
                        assert not coefficient(f, g, 3 * (len(E) - len(restrict(E, g))))
                add(b, f, -1)
            assert not reduce_by(b, primitives) and D(b) == rest
            log["Euler plane cycles"] += 1


def example():
    # An actual nonzero quotient source at the extremal numbers need not
    # yield a nonzero connecting map. Check an explicit closed lift.
    x, y, t, z = units(4)
    s = (1, 1, 1, 0)
    L = (x, y, t, s, z, z)
    P = central(4, L * 3)
    B, A = cohom(4, P, 3, 10)
    assert len(A) == 1

    def form(vectors, differentials):
        f = {((0,) * 4, 0): 1}
        for v in vectors:
            f = mul(f, v)
        for v in reversed(differentials):
            f = wedge(f, v)
        return f

    a = form((y, y, t, t, s, s, s), (x, y, t))
    u, v = (1, 0, 0, 1), (0, 1, 0, 1)
    Z = basis(cochains(4, P, 3, 10))
    assert not reduce_by(a, Z) and not D(a) and reduce_by(a, B) and wedge(a, u)
    b = scale(
        add(
            form((y, y, t, t) + ((1, 1, 1, 1),) * 4, (y, t)),
            form((y, y, t, t, s, s, s, s), (y, t)),
            -1,
        ),
        4,
    )
    assert not reduce_by(b, basis(cochains(4, P, 2, 10)))
    assert not wedge(add(a.copy(), D(b)), u)
    a1 = form((v, v, t, t) + ((1, 1, 1, 2),) * 3, (u, v, t))
    assert (
        not reduce_by(a1, Z) and not D(a1) and not reduce_by(add(a1.copy(), a, -1), B)
    )
    assert not cohom(4, P, 4, 11)[1]
    w = units(5)[-1]
    outer = (w, (1, 0, 4, 1, 1), (0, 1, 4, 1, 1))
    E = tuple(h + (0,) for h in L) + outer
    assert sparse_data(5, E)[:2] == (1, True)
    missed = Counter(len(E) - len(restrict(E, h)) for h in projective(5))
    assert min(missed) == 3
    lead = wedge(transform(a1, units(5)[:4], 5), w)
    lift = lead
    for f in outer * 3:
        lift = mul(lift, f)
    assert not D(lift)
    assert {(k[:-1] + (0,), m): c for (k, m), c in lift.items() if k[-1] == 9} == lead
    print("Rank-five hyperplanes by number missed", dict(missed), flush=True)


def run():
    check_scalar(0, (), central(0, ()))
    for r, limit in ((1, 7), (2, 5)):
        cases = {}

        def compute(M, cases=cases, r=r):
            M = tuple(sorted(M))
            if M not in cases:
                cases[M] = central(r, M)
            return cases[M]

        for n in range(limit + 1):
            for M in combinations_with_replacement(projective(r), n):
                P = compute(M)
                check_scalar(r, M, P)
                for v in projective(r):
                    check_copy(r, M, v, P, compute(M + (v,)))
                if n <= 4:
                    check_groups(r, M)
                if r == 2 and n == 4 and sparse_data(r, M)[1]:
                    check_euler_plane(M)
        print(f"Completed rank {r}", dict(log), flush=True)
    check_groups(0, ())
    x, y, z = units(3)
    for r, M in (
        (1, ()),
        (2, ()),
        (2, ((1, 0),) * 3),
        (2, ((0, 1), (1, 3), (1, 1), (2, 1))),
        (3, (x, y)),
        (3, (x, y, z, (1, 1, 1), (1, 1, 1))),
        (3, (x, x, y, z, (0, 1, 1), (2, 1, 4))),
    ):
        v = units(r)[-1]
        P = central(r, M)
        check_scalar(r, M, P)
        check_copy(r, M, v, P, central(r, M + (v,)), True)
    for r, M, W in (
        (1, (), 10),
        (2, ((0, 1),), 6),
        (2, ((1, 1),) * 3, 10),
        (3, (x, y, (1, 1, 1), z), 6),
        (3, (x, y, (1, 1, 1)) * 2, 6),
    ):
        check_saturation(r, M, W)
    print("Completed chains and saturation", dict(log), flush=True)
    circuit = units(3) + ((1, 1, 1),)
    check_groups(3, circuit)
    direct_sum = units(4) + ((1, 1, 1, 0), (0, 0, 0, 1))
    directions = ((0, 0, 1, 1), (1, 0, 0, 0), (1, 1, 1, 1), (0, 0, 0, 1))
    check_groups(4, direct_sum, ((3, 10), (4, 15)), directions)
    assert log["wedge corrections needed"] > 0
    assert log["exact corrections Q=3"] > 0
    assert log["inside boundary images"] > 0
    example()
    print("PASS", dict(log), flush=True)


if __name__ == "__main__":
    run()
