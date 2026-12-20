"""Adapted from affine-bounds/anc/grid.py.

Integer construction of affine upper certificates on a uniform grid.

The real extension and the passage through an arbitrarily long
decision tree are proved separately. No floating-point arithmetic
is used here, including in the root proposal.
"""

P, J, S = 10**6, 10**9, 10**12
T = P * J


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def jump(M, R, a, i):
    def works(g):
        X = i * T - R * (P - a) * g
        Y = i * T + R * a * g - R * T
        return g == J or (
            X > 0
            and Y >= 0
            and X**M * (M - 1) ** (M - 1) <= Y ** (M - 1) * M**M * R * T
        )

    lo, hi = -1, J
    while hi - lo > 1:
        g = (lo + hi) // 2
        if works(g):
            hi = g
        else:
            lo = g
    require(works(hi), "jump")
    return hi


def sample(u, p):
    x, r = divmod(max(0, p), T)
    return (T - r) * u[x] + (r * u[x + 1] if r else 0)


def terms(M, R, a, q):
    require(0 < a <= q <= P and a < P and 2 <= M and R > 0, "grid")
    n = (M - 1) * R
    g = [jump(M, R, a, i) for i in range(n + 1)]
    cols = [[(i * S + R - 1) // R for i in range(n + 1)]]
    for b in range(1, M):
        prior = cols[-1]
        row = []
        for i in range(n + 1):
            v, w = (P - a) * g[i], q * g[i]
            l, r = max(0, i * T - R * v), max(0, i * T - R * T + R * w)
            require(0 <= r <= i * T and 0 <= l <= i * T, "shifts")
            # Remove the current value from its own interpolation.
            stay = max(0, T - (i * T - l))
            row.append(0)
            den = (v + w) * T - w * stay
            bill = w * sample(row, l) + v * sample(prior, r)
            step = (bill + den - 1) // den if den else 0
            row[i] = max(prior[max(0, i - R)], step)
            require(
                w * sample(row, l) + v * sample(prior, r) <= (v + w) * T * row[i],
                "line comparison",
            )
        cols.append(row)
    return g, cols


def pack(v):
    require(all(0 <= i < 1 << 64 for i in v), "word size")
    return sum(n << (64 * i) for i, n in enumerate(v))


def row_text(M, R, a, q, name):
    g, cols = terms(M, R, a, q)
    fields = ",\n    ".join(hex(pack(u)) for u in cols)
    return (
        f"def {name} : Data :=\n"
        f"  ⟨{M - 1}, {R}, {a}, {q},\n"
        f"   {hex(pack(g))},\n   [{fields}]⟩\n\n"
        f"theorem {name}_ok : {name}.certificate = true := by decide +kernel\n"
        f"theorem {name}_root : {name}.root = {cols[-1][-1]} := by decide +kernel\n"
    )


def source(M, R, a, q, name):
    return (
        "import Prophet58.AffineTable\n\n"
        "namespace Prophet58.Affine.Grid\n"
        "set_option maxHeartbeats 100000000\n"
        "set_option maxRecDepth 65536\n\n"
        + row_text(M, R, a, q, name)
        + "\nend Prophet58.Affine.Grid\n"
    )
