"""Independent small checks for the frozen two-basis proof. Python standard library."""

from itertools import permutations, product


def tables(q):
    # F_4 and F_8 in polynomial coordinates, and F_2 or F_7 in prime coordinates.
    modulus = {4: 0b111, 8: 0b1011}.get(q)

    def multiply(x, y):
        if modulus is None:
            return x * y % q
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & q:
                x ^= modulus
            y >>= 1
        return z

    elements = range(q)
    add = [[x ^ y if modulus else (x + y) % q for y in elements] for x in elements]
    mul = [[multiply(x, y) for y in elements] for x in elements]
    inv = [None] + [row.index(1) for row in mul[1:]]
    neg = [row.index(0) for row in add]

    def rank(rows):
        basis = {}
        for row in rows:
            for i in range(len(row)):
                x = row[i]
                if not x:
                    continue
                if i not in basis:
                    basis[i] = [mul[inv[x]][y] for y in row]
                    break
                row = [add[y][mul[neg[x]][z]] for y, z in zip(row, basis[i])]
        return len(basis)

    return add, mul, rank


def plane(q):
    add, mul, rank = tables(q)
    d = q - 4
    points = list(product(range(1, q), repeat=2))
    directions = [(1, i) for i in range(q)] + [(0, 1)]
    values = {
        r: [add[mul[r[0]][x]][mul[r[1]][y]] for x, y in points] for r in directions
    }
    powers = [[1] for x in range(q)]
    for x, p in enumerate(powers):
        for _ in range(d + 1):
            p.append(mul[x][p[-1]])
    vectors = [
        [
            mul[powers[x][i]][powers[y][j - i]]
            for j in range(d + 2)
            for i in range(j + 1)
        ]
        for x, y in points
    ]
    columns = (d + 1) * (d + 2) // 2
    total = 0
    minimum = q**2
    for r, s in permutations(directions, 2):
        # Coefficients by x-degree in x y (r.x)(s.x).
        a, b = r
        c, e = s
        coeff = {1: mul[b][e], 2: add[mul[a][e]][mul[b][c]], 3: mul[a][c]}

        def multiplication_rank(h, coeff=coeff):
            return rank(
                [
                    [coeff.get(i - j, 0) for j in range(h + 1)]
                    for i in range(h + 5)
                    if i < q and h + 4 - i < q
                ]
            )

        for h in range(d + 1):
            assert multiplication_rank(h) == h + 1
        pencil = (r, s) == ((1, 1), (1, 2))
        if pencil:
            assert multiplication_rank(d + 1) < d + 2
        # Translate by a and normalize each matrix row, transforming b accordingly.
        for u, v in product(range(q), repeat=2):
            allowed = [
                i
                for i, (l, m) in enumerate(zip(values[r], values[s]))
                if l != u and m != v
            ]
            assert len(allowed) ** (q - 1) >= q ** (2 * (q - 3))
            assert rank(vectors[i][:columns] for i in allowed) == columns
            if pencil and not (u or v):
                assert rank(vectors[i] for i in allowed) < len(vectors[0])
            minimum = min(minimum, len(allowed))
            total += 1
    print(
        f"Q={q}, n=2, normalized cases={total}, minimum size={minimum}, "
        f"full evaluation rank={columns}, pencil loses rank at degree {d + 1} in both tests"
    )


def forced_second_row():
    # Q=2 stresses the lemmas only. For x,y,z,x+y+z, x y z (x+y+z)=0 modulo squares.
    # C_1^0 cycles at degree two must have form (a yz,b xz,c xy) by the coordinate labels.
    # At z=x+y the first two components must both equal c xy. Compare y^2, x^2 and xy.
    _, _, rank = tables(2)
    assert rank([[1, 0, 0], [0, 1, 0], [1, 0, 1], [0, 1, 1]]) == 3
    # At degree zero use the exterior quotients by singletons. All next terms vanish.
    maps = [
        [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1]],
        [[1, 0], [0, 1], [1, 1]],
        [[1], [1]],
        [[1]],
    ]
    dims = [len(m) - rank(m) for m in maps]
    assert dims == [1, 1, 1, 0]
    print(
        f"Q=2 stress only, H_1^0 in degree 2 is zero. Successive H_s^1 dimensions={dims}"
    )


if __name__ == "__main__":
    forced_second_row()
    for order in (4, 7, 8):
        plane(order)
