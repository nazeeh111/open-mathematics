"""Exercise actual division on an extension-field instance of dimension q."""

from check_fields import finite_field


def check(p, modulus):
    q, add, mult = finite_field(p, modulus)
    neg = [r.index(0) for r in add]

    def accum(poly, key, val):
        z = add[poly.get(key, 0)][val]
        if z:
            poly[key] = z
        else:
            poly.pop(key, None)

    # Matrix rows X_1 and X_1+X_i (i>1). All offsets are nonzero.
    a = [1 + i % (q - 1) for i in range(q)]
    b = [1 + (i + 1) % (q - 1) for i in range(q)]
    zero = (0,) * q

    def unit(j):
        return tuple(int(i == j) for i in range(q))

    f = {zero: 1}
    for i in range(q):
        row = {unit(0): 1, zero: neg[b[i]]}
        if i:
            row[unit(i)] = 1
        out = {}
        for k, x in f.items():
            for l, y in row.items():
                accum(out, tuple(a + b for a, b in zip(k, l)), mult[x][y])
        f = out
    assert f[(1,) * q] == 1 and f[(q,) + (0,) * (q - 1)] == 1
    assert all(max(k[1:]) <= 1 for k in f)
    # Only the first variable can exceed the degree bound in this example.
    m = {0: 1}
    for t in range(q):
        if t == a[0]:
            continue
        out = {}
        for k, x in m.items():
            accum(out, k + 1, x)
            accum(out, k, mult[x][neg[t]])
        m = out
    assert m[q - 1] == 1
    reduced = dict(f)
    count = 0
    for d in (q, q - 1):
        for k in [u for u in reduced if u[0] == d]:
            count += 1
            z = neg[reduced[k]]
            for j, h in m.items():
                accum(reduced, (d - (q - 1) + j,) + k[1:], mult[z][h])
    assert count >= 2 and reduced[(1,) * q] == 1
    assert all(max(k) < q - 1 for k in reduced)
    # Build and verify an actual nonzero evaluation on the permitted grid.
    first = next(t for t in range(1, q) if t != a[0] and t != b[0])
    x = [first] + [
        next(t for t in range(1, q) if t != a[i] and add[t][first] != b[i])
        for i in range(1, q)
    ]

    def value(poly):
        res = 0
        for k, v in poly.items():
            for t, e in zip(x, k):
                for _ in range(e):
                    v = mult[v][t]
            res = add[res][v]
        return res

    ax = [first] + [add[first][u] for u in x[1:]]
    assert all(u != t for u, t in zip(x, a)) and all(v != t for v, t in zip(ax, b))
    assert value(f) == value(reduced) != 0
    print(
        "q=n", q, "reduction steps", count, "surviving coefficient 1, grid witness", x
    )


if __name__ == "__main__":
    for p, m in ((2, [1, 1, 1]), (2, [1, 1, 0, 1]), (3, [1, 0, 1])):
        check(p, m)
