"""Replay the complete modulus-four walk identity without elimination or a spanning tree."""

from collections import Counter
from pathlib import Path
import json, sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from verify_dependence import multiply, determinant, FIELD, IDENTITY


def matrix_product(m, n):
    a, b, c, d = m
    e, f, g, h = n
    return (
        (a * e + b * g) % 5,
        (a * f + b * h) % 5,
        (c * e + d * g) % 5,
        (c * f + d * h) % 5,
    )


def neg(m):
    return tuple(-v % 5 for v in m)


I = IDENTITY


def replay(twist, file, goal=65):
    identity = (1, 0, 0, 1)
    a = (0, 1, 4, 0)
    b = (0, 4, 1, 4)
    lifts = {I: identity}
    pi = {identity: I}
    K5 = [identity]
    for h in K5:
        for g, s in ((a, 69), (b, 45)):
            u = matrix_product(h, g)
            v = multiply(pi[h], s)
            if u not in pi:
                K5.append(u)
                pi[u] = v
            else:
                assert pi[u] == v
            if v not in lifts:
                lifts[v] = u
    assert len(K5) == 120 and len(lifts) == 60

    # Reconstruct the untwisted product with a genuinely split S and the
    # twisted product with its full SL2(5) multiplication.
    def prod(x, y):
        v, m = x
        w, n = y
        h = pi[m]
        k = pi[n]
        hw = multiply(h, w)
        l = matrix_product(m, n) if twist else lifts[multiply(h, k)]
        d = FIELD[v & 3][hw >> 6] ^ FIELD[(v >> 4) & 3][(hw >> 2) & 3]
        f = FIELD[2][d]
        carry = f ^ FIELD[f][f]
        if not twist:
            carry ^= (m != lifts[h]) ^ (n != lifts[k])
        return v ^ hw, neg(l) if carry else l

    e = (0, identity)
    gs = [(goal, identity), (0, a), (0, b)]
    # a,b are the chosen section on both generator images.
    assert lifts[69] == a and lifts[45] == b

    def power(x, n):
        z = e
        for _ in range(n):
            z = prod(z, x)
        return z

    k = prod(gs[1], gs[2])
    K = [power(k, i) for i in range(5)]
    assert power(k, 5) == e and len(set(K)) == 5

    def canon(x):
        return min(prod(k, x) for k in K)

    verts = [canon(e)]
    idx = {verts[0]: 0}
    steps = []
    for x in verts:
        nn = []
        for g in gs:
            y = canon(prod(x, g))
            if y not in idx:
                idx[y] = len(verts)
                verts.append(y)
            nn.append(idx[y])
        steps.append(nn)
    assert len(idx) == 6144
    backwards = [[None] * 3 for v in verts]
    for i, nxt in enumerate(steps):
        for j, k in enumerate(nxt):
            backwards[k][j] = i
    inv = []
    for g in gs:
        v = e
        while prod(v, g) != e:
            v = prod(v, g)
        inv.append(v)
    values = {"": e}

    def walk_value(w):
        if w not in values:
            x = e
            for s in w:
                x = prod(x, gs[int(s)] if s in "012" else inv["abc".index(s)])
            values[w] = x
        return values[w]

    counts = [0] * (3 * len(verts))

    def label(i, w, c):
        start = i
        for s in w:
            if s in "012":
                j = int(s)
                counts[3 * i + j] += c
                i = steps[i][j]
            else:
                j = "abc".index(s)
                i = backwards[i][j]
                counts[3 * i + j] -= c
        assert i == start

    data = json.loads(file.read_text())
    freq = Counter()
    target_sum = 0
    target_word = data.get("target_word", "0")
    target_value = walk_value(target_word)
    assert pi[target_value[1]] == I
    expected_d = 3 if "-det3." in file.name else 1
    assert determinant(target_value[0]) == expected_d
    for c, u, w in data["fourth"]:
        assert 1 <= c <= 3
        x = walk_value(w)
        assert power(x, 4) == e
        if w == target_word:
            freq["target"] += 1
            target_sum += c
        else:
            assert pi[x[1]] != I or determinant(x[0]) == 0
            freq["bad"] += 1
        label(idx[canon(walk_value(u))], w * 4, c)
    for u, w in data["doubled_identity"]:
        assert walk_value(w) == e
        label(0, w, 2)
        label(idx[canon(walk_value(u))], w, 2)
    assert target_sum % 2 and all(v % 4 == 0 for v in counts)
    print(
        file.name,
        dict(freq),
        "target coefficient sum",
        target_sum,
        "doubled identity pairs",
        len(data["doubled_identity"]),
        "all",
        len(counts),
        "edges zero mod 4.",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    t = int(sys.argv[1])
    p = Path(__file__).resolve().parent
    replay(t, p / (sys.argv[2] if len(sys.argv) > 2 else f"dependence-{t}.json"))
