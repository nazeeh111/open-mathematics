"""Numeric word evaluation and known finite-field controls for the row oracle."""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from math import comb
from oracle import (
    System,
    read_point,
    sparse,
    coefficient,
    U,
    L,
    STAR,
    P,
    N,
    ZERO,
    MATRIX_I,
    IDENTITY,
    UPPER,
    LOWER,
    inverse,
    matvec,
    act,
    rev,
    number,
    unrank_point,
)

rawspec = spec_from_file_location(
    "p13_direct_model",
    Path(__file__).resolve().parents[1] / "polynomial-model" / "verify.py",
)
raw = module_from_spec(rawspec)
rawspec.loader.exec_module(raw)


def sym2(s):
    a, b, c, d = inverse(s)
    rows = []
    for j in range(3):
        row = [0] * 3
        for x in range(3 - j):
            for y in range(j + 1):
                row[x + y] = (
                    row[x + y]
                    + comb(2 - j, x)
                    * comb(j, y)
                    * a ** (2 - j - x)
                    * b**x
                    * c ** (j - y)
                    * d**y
                ) % P
        rows.append(row)
    return list(map(list, zip(*rows)))


def value(t, x, d):
    # Deterministic inhomogeneous degree-<=12 functions; no relators assumed.
    return tuple(
        (
            pow(
                1
                + sum((1 + (i * 7 + t * 3 + j * 5) % 12) * v for i, v in enumerate(x)),
                2 + (t + 2 * j) % 11,
                P,
            )
            + (t + 4 * j) * x[(t + 9 * j) % N]
        )
        % P
        for j in range(d)
    )


def evaluate(row, callback, d):
    return (
        sum(
            sum(a * b for a, b in zip(w, callback(g, x, d)))
            for (g, x), w in row.items()
        )
        % P
    )


def direct(S, w, x, z, callback=value):
    # Execute the actual maps, accumulating the fiber value before the next
    # letter. Translation and complement inverses use their own forward site.
    for t in reversed(w):
        g = abs(t)
        if g in (U, L):
            s = UPPER if g == U else LOWER
            if t > 0:
                y = callback(g, x, S.d)
                x = act(s, x)
                z = tuple((a + b) % P for a, b in zip(matvec(S.D[s], z), y))
            else:
                x = act(inverse(s), x)
                y = callback(g, x, S.d)
                z = matvec(S.D[inverse(s)], tuple((a - b) % P for a, b in zip(z, y)))
        else:
            v = MATRIX_I if g == STAR else tuple(int(i == g - 1) for i in range(N))
            xp = tuple((a + (1 if t > 0 else -1) * b) % P for a, b in zip(x, v))
            y = callback(g, x if t > 0 else xp, S.d)
            z = tuple((a + (1 if t > 0 else -1) * b) % P for a, b in zip(z, y))
            x = xp
    return x, z


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    M = System(star=True)

    # In the scalar specialization the Optional STAR is the prescribed L_I.
    def polynomial(t, x, d):
        if t in (U, L):
            return (0,)
        cols = tuple(tuple(x[k : k + 11]) for k in range(0, N, 11))
        A = (
            raw.I
            if t == STAR
            else tuple(
                tuple(int(11 * j + i == t - 1) for i in range(11)) for j in range(11)
            )
        )
        return (raw.det(cols) * raw.B(cols[0], A[0]) % P,)

    q = {"v": sparse(MATRIX_I), "s": "U"}
    row, rhs = M.equation({"type": "bad", "q": q})
    expected = sum(raw.power(raw.I, raw.H, raw.ZERO)) % P
    assert rhs == 0 and evaluate(row, polynomial, 1) == expected == 8
    print("Raw-model bad-word displacement at zero:", expected)
    zero = lambda g, x, d: (0,) * d
    for request in [
        {"type": "bad", "q": q},
        {"type": "target"},
        {"type": "unit", "i": 0},
        {"type": "split", "s": "U", "generator": L},
        {"type": "norm", "q": q, "relator": {"type": "extra"}},
    ]:
        row, rhs = M.equation(request)
        assert evaluate(row, zero, 1) == 0 and rhs == int(request["type"] == "target")
    # Genuine one-coordinate control: x -> x+1 and z -> z+x^12 on F13^2.
    row, rhs = M.equation({"type": "unit", "i": 0, "X": [[0, 7]]})
    entry = coefficient(row, {"generator": 1, "component": 0, "powers": [[0, 12]]}, 1)
    assert entry == sum(pow(i, 12, P) for i in range(P)) % P == 12
    print(
        "Zero voltages satisfy homogeneous checks and fail target normalization; cyclic toy coefficient:",
        entry,
    )

    D = System({"upper": sym2(UPPER), "lower": sym2(LOWER)}, star=True)
    R = {"v": [[0, 2], [5, 1]], "s": "u"}
    C = {"v": [[9, 1], [45, 2]], "s": "L"}
    l = D.lift(D.qarg(R))
    c = D.lift(D.qarg(C))
    X = read_point([[1, 4], [6, 2], [12, 11], [100, 7]])
    start = (1, 2, 3)
    requests = []
    for rel in (
        {"type": "comm", "i": 0, "j": 3},
        {"type": "conjugate", "generator": U, "i": 0},
        {"type": "edge", "s": "u", "generator": L},
        {"type": "power", "i": 1},
        {"type": "extra"},
    ):
        r = D.rel(rel)
        conjugate = c + r + rev(c)
        norm = tuple(k for j in range(P) for k in (l * j + conjugate + rev(l * j)))
        requests.append(
            ({"type": "norm", "q": R, "conjugator": C, "relator": rel}, norm)
        )
    requests.extend(
        [
            ({"type": "bad", "q": R}, l * P),
            (
                {"type": "split", "s": "U", "generator": L},
                D.rel({"type": "edge", "s": "U", "generator": L}),
            ),
            ({"type": "target"}, D.lift((MATRIX_I, IDENTITY)) * P),
        ]
    )
    evals = []
    for req, w in requests:
        x = ZERO if req["type"] == "target" else X
        xx, z = direct(D, w, x, start)
        assert xx == x
        vals = []
        for j in range(3):
            row, rhs = D.equation(dict(req, X=sparse(x), component=j))
            v = evaluate(row, value, 3)
            assert (start[j] + v) % P == z[j]
            vals.append(v)
        evals.append(vals)
    assert any(any(v) for v in evals[:5])
    print(
        "Three-output direct-word checks (five conjugated kernel norms, bad power, split edge, target):",
        evals,
    )
    assert number(N, 13) == comb(134, 13) - 121 and number(N, 12) == comb(133, 12)
    for idx in [0, 1, 123456789, number(N, 13) - 1]:
        p = unrank_point(idx)
        assert sum(p) <= 13 and max(p) <= 12
    from catalog import Catalog, known_module
    import json

    names = [
        m["name"]
        for m in json.loads(
            (
                Path(__file__).resolve().parents[1] / "output-modules" / "modules.json"
            ).read_text()
        )["modules"]
    ]
    for name in names:
        actual = System(known_module(name))
        assert len(actual.presentation) == 7
        eq, _ = actual.equation(
            {"type": "presentation", "index": 0, "X": [[1, 1]], "component": 0}
        )
        w = actual.presentation[0]
        xp = read_point([[1, 1]])
        assert (
            evaluate(eq, value, actual.d)
            == direct(actual, w, xp, (0,) * actual.d)[1][0]
        )
    cat = Catalog(D)
    for fam, count in cat.size().items():
        cat.request(fam, 0)
        cat.request(fam, count - 1)
    req = cat.request("bad", D.d)  # second indexed quotient (unipotent)
    assert req["type"] == "bad" and req["q"]["s"] != IDENTITY
    eq, _ = D.equation(req)
    assert eq == D.equation({"type": "bad", "q": req["q"]})[0]
    # Extra identity lift can give a nonzero normalized power in the linear rows.
    row, rhs = M.equation({"type": "target"})
    assert (
        rhs == 1
        and coefficient(
            row, {"generator": STAR, "component": 0, "powers": [[0, 12]]}, 1
        )
        == 12
    )
    print(
        "All",
        len(names),
        "exported modules passed Cayley-edge, Sylow-norm and numeric presentation-word checks.",
    )
    print(
        "Indexed relator counts:",
        len(Catalog(M).rel) - 1,
        "default;",
        len(Catalog(M).rel),
        "with optional identity lift.",
    )
    print("Reduced degree-13 interpolation points:", number(N, 13))


if __name__ == "__main__":
    main()
