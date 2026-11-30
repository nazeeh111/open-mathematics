"""Verify a pure tensor dependence using explicit lawful four-point orbits."""

import json
import sys
from pathlib import Path


# This verifier uses the independent matrix multiplication from the scalar
# dependence check. It never calls the class-two search implementation.
def verify(folder, size, kind):
    sys.path.insert(0, str(folder.parent))
    from verify_dependence import determinant, multiply, IDENTITY

    I = IDENTITY
    S = [g for g in range(256) if determinant(g) == 1]
    tab = {s: [multiply(s, t) for t in range(256)] for s in S}
    inv = {s: next(t for t in S if tab[s][t] == I) for s in S}

    def product(x, y):
        a, h = x
        b, k = y
        return a ^ tab[h][b], tab[h][k]

    def inverse(x):
        a, h = x
        k = inv[h]
        return tab[k][a], k

    def power(x, n):
        u = (0, I)
        for _ in range(n):
            u = product(u, x)
        return u

    shear = I ^ 4
    if size in (96, 15360):
        hs = [
            shear,
            20
            if size == 96
            else next(
                h
                for h in S
                if h != I
                and power((0, h), 3) == (0, I)
                and tab[shear][h] != I
                and power((0, tab[shear][h]), 5) == (0, I)
            ),
        ]
    else:
        hs = [shear, I ^ 8] if size in (256, 1024) else [shear]
    base = (
        [16, 64]
        if size in (32, 96, 256)
        else [16, 32, 64, 128]
        if size in (512, 1024)
        else [I]
    )
    gens = [(a, I) for a in base] + [(0, h) for h in hs]
    group = [(0, I)]
    index = {group[0]: 0}
    for x in group:
        for g in gens:
            y = product(x, g)
            if y not in index:
                index[y] = len(group)
                group.append(y)
    assert len(group) == size
    e = group[0]

    def bad(g):
        return power(g, 4) == e and (g[1] != I or determinant(g[0]) == 0)

    relations = json.loads((folder / f"linear-{size}.json").read_text())
    piv = {}
    for row in relations:
        assert len(row) == 4 and len(set(row)) == 4
        seq = [group[i] for i in row]
        q = product(seq[1], inverse(seq[0]))
        assert bad(q) and all(product(q, seq[i]) == seq[(i + 1) % 4] for i in range(4))
        v = sum(1 << i for i in row)
        while v.bit_length() in piv:
            v ^= piv[v.bit_length()]
        assert v  # independence is optional mathematically
        piv[v.bit_length()] = v
    p = []
    D = 0

    def indices(v):
        while v:
            b = v & -v
            yield b.bit_length() - 1
            v ^= b

    for i in range(size):
        row = piv.get(i + 1)
        if row is None:
            p.append(1 << D)
            D += 1
        else:
            z = 0
            for j in indices(row ^ (1 << i)):
                z ^= p[j]
            p.append(z)
    for row in relations:
        for s in gens:
            u = 0
            for i in row:
                u ^= p[index[product(group[i], s)]]
            assert u == 0
    for g in group:
        if bad(g):
            u = 0
            for j in range(4):
                u ^= p[index[power(g, j)]]
            assert u == 0
    if kind == "linear":
        print(
            f"{len(relations)} independent lawful orbits; span right-invariant and contains all basepoint norm seeds; exact quotient dimension {D}."
        )
        return

    def tensor(a, b):
        # Reverse the tensor factors relative to the search layout.
        return sum(a << (D * j) for j in indices(b))

    def bracket(a, b):
        return tensor(a, b) ^ tensor(b, a)

    def ordered_trace(sequence):
        out = prefix = 0
        for u in sequence:
            out ^= tensor(prefix, u)
            prefix ^= u
        return out

    correction = {}
    if kind == "mixed":
        # Eliminate the lawful seed coordinates, keeping their actual ordered
        # four-letter walks. Changing basis in Y does not affect this identity.
        forms = {}
        for row in relations:
            v = sum(1 << i for i in row)
            t = ordered_trace([p[i] for i in row])
            while v.bit_length() in forms:
                mask, other = forms[v.bit_length()]
                v ^= mask
                t ^= other
            assert v
            forms[v.bit_length()] = v, t
        for i in range(size):
            row = forms.get(i + 1)
            t = 0
            if row:
                v, t = row
                for j in indices(v ^ (1 << i)):
                    t ^= correction[j]
            correction[i] = t
        for row in relations:
            t = ordered_trace([p[i] for i in row])
            for i in row:
                t ^= correction[i]
            assert t == 0
    terms = json.loads((folder / f"{kind}-{size}.json").read_text())
    total = 0
    for item in terms:
        if kind == "quadratic":
            q, i, j = item
            tag = "inv"
        else:
            tag, q, i, j = item
        q = group[q]
        assert bad(q)

        def orbit(i):
            return [p[index[product(power(q, k), group[i])]] for k in range(4)]

        a = orbit(i)
        b = orbit(j)
        if tag == "single":
            assert i == j and correction
            w = ordered_trace(a)
            for k in range(4):
                w ^= correction[index[product(power(q, k), group[i])]]
            total ^= w
        elif tag == "inv":
            assert power(q, 2) == e
            u = a[0] ^ a[1]
            v = b[0] ^ b[1]
            total ^= tensor(u, u) if i == j else bracket(u, v)
        elif tag == "central":
            for u in a:
                total ^= tensor(u, u)
        else:
            assert tag == "polar"
            for k in range(4):
                for l in range(k + 1, 4):
                    total ^= bracket(b[k], a[l])
    u = p[0] ^ p[index[(I, I)]]
    assert total == tensor(u, u)
    print(
        f"{len(relations)} lawful independent orbit relations; dimension {D}; {len(terms)} tensor terms verified."
    )


if __name__ == "__main__":
    verify(Path(sys.argv[1]).resolve(), int(sys.argv[2]), sys.argv[3])
