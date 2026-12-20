"""Two simple poles between the same singular endpoints."""

from collections import Counter
from fractions import Fraction as F
from math import prod
from mirrors import allwords, basis, bound, residue
from positions import split, valuation
from arithmetic import norm_part
from delays import initial, packing, signed


def paired_indices():
    for i, h, w, c in allwords(4):
        shared = [(p, a, j, b) for p, a, j, b in c if type(j) != int]
        if not shared:
            continue
        ((p, a, holes, b),) = shared
        assert holes == (a + 1, a + 2) and b == a + 3
        assert all(valuation(w[u].denominator, p) == 1 for u in holes)
        levels = [valuation(norm_part(w[u]), p) for u in (a, b)]
        if min(levels) == 1 and max(levels) > 1:
            continue
        assert p == 5 and a == 2 + int(i == 58)
        assert (min(levels) >= 2) == (i in (4, 40, 58))
        yield i, (h, w, c)


data4 = dict(paired_indices())
assert set(data4) == {4, 9, 18, 40, 58}


def shapes(i):
    h, w, c = data4[i]
    G = 4 if i in (9, 18) else 3
    e = len(w)
    cap = 1 << (e + h)
    # k non-seam gaps of U occur at least four times, r-m gaps of W twice.
    # The exponent cap already absorbs all unrestricted sign rotations.
    limit = 0
    while cap * 3 ** (limit + 1) >= 85 * 4 ** (limit + 1):
        limit += 1
    for k in range(limit + 1):
        for r in range(limit + 1):
            # A central H changes the quadratic character of the ratio modulo five.
            if (
                G == 3
                and (k + r) % 2 == int(i == 4)
                and 2 ** (e + h) * (G + 2) ** (k + 1) * 3 ** (r + 1)
                >= 85 * 2 ** ((G + 1) * (k + 1) + 2 * (r + 1))
            ):
                yield i, k, r, 0, "middle"
            if (k + r) % 2 != int(i != 4):
                continue
            for m in range(min(k, r) + 1):  # W|U equal pairs
                if m and G == 4:
                    continue
                if 2 ** (e + h) * (G + 2) ** k * 3 ** (r - m) * (G + 1) < 85 * 2 ** (
                    (G + 1) * k + 2 * (r - m) + G
                ):
                    continue
                yield i, k, r, m, "sum"
                if G == 3:
                    if k > m:
                        yield i, k, r, m, "right"  # w>u
                    if r > m:
                        yield i, k, r, m, "left"


def build(i, k, r, m, mode):
    """Realize V-transpose as W P-inverse U, reducing equal gaps at the join."""
    h, w, c = data4[i]
    G = 4 if i in (9, 18) else 3
    init = not m and mode == "sum"
    L = k + r - 2 * m + (mode == "middle")
    gapsizes = [k, k, k, L, r] + ([k] if G == 4 else [])
    if i == 40:
        gapsizes.append(0)
    off = int(i == 58)
    if off:
        gapsizes.insert(0, 0)
    word = []
    pos = []
    links = []
    eq = []
    for t, z in enumerate(w):
        pos.append(len(word))
        word.append(z)
        if t < len(gapsizes):
            word.extend([F(1)] * gapsizes[t])
    n = len(word) - 1

    def equality(x, y):
        eq.append(tuple(x.get(t, 0) - y.get(t, 0) for t in range(n)))

    def rel(a, b, sign):
        assert a != b
        links.append((min(a, b), max(a, b), sign))

    def match(x, y, mod, sign):
        _, _, v = split(w, mod)
        assert (v[x] ** 2 - v[y] ** 2) % mod == 0
        rel(pos[x], pos[y], 1 if (v[x] - sign * v[y]) % mod == 0 else -1)

    def mirror(l, r):
        a = pos[l]
        b = pos[r]
        for j in range(k + 1):
            equality({a + j: 1}, {b - j - 1: 1})
            if j:
                rel(a + j, b - j, -1)

    for p, a, j, b in c:
        if type(j) == int:
            assert j == a + 1 and b == j + 1
            match(a, b, p, -1)
            mirror(a, b)
    match(off + 2, off + 5, 5, -1)
    if G == 4:
        match(1, 6, 5, -1)
        mirror(1, 6)
    # u and v are residues at the poles after clearing.
    u, v = (int(w[t + off] * 5) for t in (3, 4))
    x = (1 if init else -1) * pow(2, k - r, 5) * u
    if mode != "middle":
        assert (x * x - v * v) % 5 == 0
        rel(pos[3 + off], pos[4 + off], 1 if (x - v) % 5 == 0 else -1)
    a = pos[2 + off]
    b = pos[4 + off]
    end = pos[4 + off]
    # Equating lengths and the first Laurent coefficients.
    equality({a + j: 1 for j in range(k + 1)}, {b + j: 1 for j in range(r + 1)})
    free = (0,) if off else (pos[5],) if i == 40 else ()
    if mode == "middle":
        for j in range(k + 1):
            equality({a + j: 1}, {a + 2 * k + 1 - j: 1})
            if j:
                rel(a + j, a + 2 * k + 2 - j, -1)
        for j in range(r + 1):
            equality({b + j: 1}, {b - 1 - j: 1})
            if j:
                rel(b + j, b - j, -1)
        return tuple(word), links, eq, free, gapsizes
    for j in range(m):
        equality({a + j: 1}, {b + r - j: 1})
        rel(a + j + 1, b + r - j, 1 if mode == "sum" and j == m - 1 else -1)
    # Index of gap t of V^T is end-1-t; R sign t (1 based) is minus sign at end-t.
    for j in range(r - m):
        equality({b + j: 1}, {end - 1 - j: 1})
        rel(b + j + 1, end - j - 1, 1 if mode == "left" and j == r - m - 1 else -1)
    for j in range(m + 1, k + 1):
        equality({a + j: 1}, {end - 1 - (r - m) - (j - m): 1})
        rel(a + j, end - (r - m) - (j - m), 1 if mode == "right" and j == m + 1 else -1)
    # the seam
    equality(
        {end - 1 - (r - m): 1},
        {
            a + m: (-1 if mode == "right" else 1),
            b + r - m: (-1 if mode == "left" else 1),
        },
    )
    return tuple(word), links, eq, free, gapsizes


def paired():
    for i in data4:
        h, w, _ = data4[i]
        for kind in shapes(i):
            g, links, eq, free, d = build(*kind)
            rays = initial(len(g) - 1, eq)
            if not rays:
                print("shared", *kind, "empty")
                continue
            wt = F(85) * F(2) ** (sum(d) - h)
            powers = Counter(zip(*rays))
            if 2 * prod(n + 1 for n in powers.values()) < wt:
                print("shared", *kind, "count")
                continue
            piv = basis(rays)
            total = 0
            ok = 0
            tests = {}
            for word in signed(g, links):
                sig = residue(word, piv)
                if sig not in tests:
                    tests[sig] = bound(
                        word,
                        [(int(i == 58), len(g) - 1 - int(i == 40))],
                        packing(rays)[2],
                        wt,
                    )
                total += 1
                ok += tests[sig]
            print("shared", *kind, len(g), len(rays), wt, total, len(tests), ok)
            if ok:
                yield i, tuple(d), g, links, eq, free
