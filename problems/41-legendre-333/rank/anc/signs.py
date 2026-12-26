"""Finish the sign choices with all lag equations over the integers."""

from collections import Counter
from itertools import combinations, product
from residues import multiplicity_weights


def record(data, basis):
    w = list(map(int, data.split()))
    i, _, _, mode, n = w[:5]
    h = 5 + 2 * (7 if mode else 9)
    axes = w[h : h + 3]
    rev = [sum((a & m).bit_count() % 2 << j for j, a in enumerate(axes)) for m in range(8)]
    assert sorted(rev) == list(range(8))
    weights = [w[j : j + 7] for j in range(h + 3, len(w), 7)]
    assert len(weights) == n
    return basis[i], rev, weights


def fixed(t):
    weights = [list(multiplicity_weights(t, n, (1, 2, 4))) for n in t["multiplicities"]]
    return t, list(range(8)), weights


def mul(u, m, v):
    a, b, c = u
    x, y, z = v
    d, e, f, g, h, i, j, k, l = m
    return a * (d * x + e * y + f * z) + b * (g * x + h * y + i * z) + c * (j * x + k * y + l * z)


def rank(vs):
    return any(
        a * (e * i - f * h) + b * (f * g - d * i) + c * (d * h - e * g)
        for (a, b, c), (d, e, f), (g, h, i) in combinations(set(map(tuple, vs)), 3)
    )


def solve(n, eq):
    basis = {}
    for a, b in eq:
        b %= 2
        while a:
            j = a.bit_length() - 1
            if j not in basis:
                basis[j] = (a, b)
                break
            r, s = basis[j]
            a ^= r
            b ^= s
        if not a and b:
            return None
    fixed = 0
    out = []
    for i in range(n):
        if i not in basis:
            out.append(1 << i)
            continue
        a, b = basis[i]
        if (a & fixed).bit_count() % 2 != b:
            fixed |= 1 << i
        for j, x in enumerate(out):
            if (a & x).bit_count() % 2:
                out[j] |= 1 << i
    return fixed, out


def basisvals(label):
    H = ((0, 0), (1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1))
    return [H[label // 7**j % 7] for j in range(5, -1, -1)]


def direct(t, z):
    result = []
    for u in z:
        if u == (0, 0, 0):
            result.append([0] * 12)
            continue
        a = [
            (s, p)
            for p, r in zip(t["labels"], t["Q"])
            for s in (-1, 1)
            if tuple(s * v for v in r) == u
        ]
        ((s, p),) = a
        result.append([s * x for pair in basisvals(p) for x in pair])
    assert tuple(map(sum, zip(*result))) == tuple(t["axis"])
    rows = []
    for w in result:
        rows.append([[w[k + i % 3 * 2 + i // 3] if i < 6 else 0 for i in range(9)] for k in (0, 6)])
    for d in range(37):
        f = [
            sum(
                a[i] * b[(i + r) % 9]
                for j in range(37)
                for a, b in zip(rows[j], rows[(j + d) % 37])
                for i in range(9)
            )
            for r in range(9)
        ]
        assert all(f[i] - f[i % 3 + 6] == 167 * (not i and not d) for i in range(6))
    return result


def lift(plan, labels):
    t, rev, weights = plan
    assert len(labels) == 3 and all(0 <= x < (1 << 37) for x in labels)
    y = [0]
    for u in labels:
        y += [v ^ u for v in y]
    assert [x.bit_count() for x in y[1:]] in weights
    q = [rev.index(sum((x >> i & 1) << j for j, x in enumerate(labels))) for i in range(37)]
    typ = [[] for _ in range(8)]
    for a, b in zip(t["masks"], t["Q"]):
        assert a == sum((v % 2) << j for j, v in enumerate(b)) and a
        typ[a].append(tuple(b))
    for i, data in enumerate(typ):
        if len(data) > 1:
            a, b = data
            typ[i] = [tuple((x + s * y) // 2 for x, y in zip(a, b)) for s in (1, -1)]
    atoms = []
    at = []
    for v in q:
        assert not v or typ[v]
        at.append(list(range(len(atoms), len(atoms) + len(typ[v]))))
        atoms += typ[v]
    n = len(atoms)
    eq = []
    for i, a in enumerate(t["W"]):
        r = sum(p[i] for p in atoms) - a
        assert r % 2 == 0
        eq.append((sum(1 << j for j, w in enumerate(atoms) if w[i] % 2), r // 2))
    for M in t["powers"]:
        entries = {(u, v): mul(u, M, v) for u in set(atoms) for v in set(atoms)}
        for d in range(1, 19):
            c = 0
            r = 0
            for i in range(37):
                l = (i + d) % 37
                for u in at[i]:
                    for v in at[l]:
                        j = entries[atoms[u], atoms[v]]
                        c += j
                        if j % 2:
                            r ^= (1 << u) ^ (1 << v)
            assert c % 2 == 0, (t["ix"], d, M, labels)
            eq.append((r, c // 2))
    s = solve(n, eq)
    if s is None:
        return -1
    a, h = s
    assert len(h) <= 16
    todo = [a]
    for v in h:
        todo.extend([p ^ v for p in todo])
    for r in todo:
        assert all((x & r).bit_count() % 2 == y % 2 for x, y in eq)
        vals = [
            tuple(sum((1 - 2 * (r >> j & 1)) * atoms[j][l] for j in p) for l in range(3))
            for p in at
        ]
        if tuple(map(sum, zip(*vals))) != tuple(t["W"]) or not rank(vals):
            continue
        if all(
            sum(mul(u, M, v) for u, v in zip(vals, vals[d:] + vals[:d])) == 0
            for d in range(1, 19)
            for M in t["coeff"]
        ):
            raise ValueError(("harmonic solution", t["ix"], direct(t, vals)))
    return len(h)


def decimate(m, k):
    return sum(1 << (j * k % 37) for j in range(37) if m >> j & 1)


def inverse_masks(raw):
    lines = raw.splitlines()
    assert lines.pop() == "total 114" and len(set(lines)) == len(lines) == 114
    for line in lines:
        word, a, b, h = line.split()
        assert word == "inverse"
        a, b, h = int(a), int(b), int(h)
        assert decimate(a, 36) == a and decimate(b, 36) == b and (a & b) == b and a & b & 1
        assert all(
            sum((a >> i & 1) * (b >> ((j - i) % 37) & 1) for i in range(37)) % 2 == int(j == 0)
            for j in range(37)
        )
        starts = [j for j in range(1, 19) if a >> j & 1 and not b >> j & 1]
        rest = [j for j in range(1, 19) if not a >> j & 1]
        assert h % 2 == 0
        if any(decimate(a, k) < a for k in range(1, 37)):
            continue
        for ex in combinations(rest, h // 2):
            for sel in product((-1, 1), repeat=len(starts)):
                z = sum(1 << ((x * y) % 37) for x, y in zip(sel, starts))
                z += sum((1 << x) + (1 << (37 - x)) for x in ex)
                yield a, b, z


def finish(plan, words, independent=True):
    count = Counter()
    for u in words:
        r = lift(plan, u)
        count[r] += 1
        if independent:
            from check_signs import check

            assert check(plan[0], plan[1], u) == r
    return count
