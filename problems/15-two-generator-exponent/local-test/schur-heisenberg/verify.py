"""Check raw-edge parity using a projective matrix section and its Schur cocycle."""

from itertools import product
from collections import Counter
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from verify_dependence import multiply as mat4, determinant, FIELD, IDENTITY


def mm(a, b):
    return tuple(
        sum(a[2 * i + j] * b[2 * j + k] for j in range(2)) % 5
        for i, k in product(range(2), repeat=2)
    )


def minus(a):
    return tuple(-v % 5 for v in a)


def canon(a):
    return min(a, minus(a))


mI = (1, 0, 0, 1)
mA = (0, 1, 4, 0)
mB = (0, 4, 1, 4)
I = IDENTITY
section = {I: mI}
group4 = [I]
for x in group4:
    for a, u in [(69, mA), (45, mB)]:
        y = mat4(x, a)
        s = canon(mm(section[x], u))
        if y not in section:
            section[y] = s
            group4.append(y)
        else:
            assert section[y] == s
assert len(group4) == 60 and len(set(section.values())) == 60
t4 = {h: [mat4(h, v) for v in range(256)] for h in group4}
schur = {
    (h, k): int(mm(section[h], section[k]) != section[t4[h][k]])
    for h, k in product(group4, repeat=2)
}
for h, k in product(group4, repeat=2):
    v = mm(section[h], section[k])
    w = section[t4[h][k]]
    assert v == (minus(w) if schur[h, k] else w)


def cocycle(a, b):
    a0 = (a & 3, (a >> 4) & 3)
    b1 = ((b >> 2) & 3, b >> 6)
    f = FIELD[a0[0]][b1[1]] ^ FIELD[a0[1]][b1[0]]
    x = FIELD[2][f]
    return x ^ FIELD[x][x]


def mul(x, y):
    a, h, c = x
    b, k, d = y
    v = t4[h][b]
    return a ^ v, t4[h][k], c ^ d ^ schur[h, k] ^ cocycle(a, v)


e = (0, I, 0)
t = (0, I, 1)
gens = [(I, I, 0), (0, 69, int(section[69] != mA)), (0, 45, int(section[45] != mB))]


def power(g, n):
    v = e
    for _ in range(n):
        v = mul(v, g)
    return v


assert power(gens[0], 2) == t and power(gens[1], 2) == t
k = mul(gens[1], gens[2])
K = [power(k, i) for i in range(5)]
assert power(k, 5) == e and len(set(K)) == 5


def coset(x):
    return min(mul(k, x) for k in K)


verts = [coset(e)]
ids = {verts[0]: 0}
step = []
for u in verts:
    nn = []
    for s in gens:
        v = coset(mul(u, s))
        if v not in ids:
            ids[v] = len(verts)
            verts.append(v)
        nn.append(ids[v])
    step.append(nn)
assert len(verts) == 6144


def check_certificate():
    records = json.loads(Path(__file__).with_name("dependence.json").read_text())
    edge = set()
    counts = Counter()
    types = {}
    for start, word in records:
        assert all(s in "012" for s in start + word)
        if word not in types:
            x = e
            for s in word:
                x = mul(x, gens[int(s)])
            assert power(x, 4) == e
            if word == "0":
                assert power(x, 2) == t
                types[word] = "target"
            else:
                assert x[1] != I or determinant(x[0]) == 0
                types[word] = "bad"
        counts[types[word]] += 1
        i = 0
        for s in start:
            i = step[i][int(s)]
        orig = i
        for s in word * 4:
            j = int(s)
            ed = (i, j)
            if ed in edge:
                edge.remove(ed)
            else:
                edge.add(ed)
            i = step[i][j]
        assert i == orig
    assert counts["target"] % 2 == 1 and not edge
    print(
        "Verified",
        len(records),
        "terms:",
        dict(counts),
        "; all 18432 edge totals even.",
    )


def check_structure():
    # Count rank-one matrices which occur as squares of bad elements.
    rankone = {v for v in range(1, 256) if determinant(v) == 0}
    square_witnesses = set()
    bad_count = 0
    for v, h, j in product(range(256), group4, range(2)):
        x = (v, h, j)
        sq = mul(x, x)
        if power(sq, 2) == e and (h != I or not determinant(v)):
            bad_count += 1
            if h != I and sq[1] == I:
                square_witnesses.add(sq[0])
        # Every 2-element in the quotient Q has preimages of order <=4 in J1.
        if t4[h][h] == I:
            assert power(x, 4) == e
    assert rankone <= square_witnesses and len(rankone) == 75 and bad_count == 7832
    # Field squaring on SL2(4) lifts to conjugation on SL2(5).
    u = (1, 1, 1, 4)
    ui = (3, 3, 3, 2)
    assert mm(u, ui) == mI and mm(ui, u) == mI

    def field_square(v):
        return sum(FIELD[(v >> j) & 3][(v >> j) & 3] << j for j in [0, 2, 4, 6])

    for h, p in section.items():
        assert canon(mm(mm(u, p), ui)) == section[field_square(h)]

    def move(v):
        w = field_square(v)
        return (w & 51) | (FIELD[2][(w >> 2) & 3] << 2) | (FIELD[2][w >> 6] << 6)

    for v in range(256):
        assert determinant(move(v)) == FIELD[2][FIELD[determinant(v)][determinant(v)]]
        for w in range(256):
            assert cocycle(move(v), move(w)) == cocycle(v, w)
    assert determinant(move(I)) == 2 and power((move(I), I, 0), 2) == t
    print(
        "Checked all 75 rank-one square witnesses, twist central squares, and the field-square/column automorphism."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check_structure()
    check_certificate()
