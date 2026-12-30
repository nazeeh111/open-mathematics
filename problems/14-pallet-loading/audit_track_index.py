from collections import defaultdict
from random import Random

from track_arrays import full
from track_bounds import admissible
from track_index import C, Table, moments

rng = Random(811)


def tables(k, s, h, op):
    a = full(k, s, h, op)
    t = Table(k, s, h, op)
    # Infer labels via bipartite layer consistency and recover global additive shift.
    inc = defaultdict(list)
    for c, row in enumerate(a):
        for j, (u, x, w) in enumerate(row):
            inc[w].append((x, u, j, c))
    E = {0: 0}
    L = {}
    pos = [0]
    for c in pos:
        for u, x, w in a[c]:
            if w in L:
                assert L[w] == E[c] + u
            else:
                L[w] = E[c] + u
                for _, v, _, b in inc[w]:
                    if b in E:
                        assert E[b] == L[w] - v
                    else:
                        E[b] = L[w] - v
                        pos.append(b)
    assert len(E) == h and len(L) == s
    shift = next(z for z in range(t.bot, t.top + 1) if t.count(z)) - min(L.values())
    for D in (E, L):
        for x in D:
            D[x] += shift
    for z in range(t.bot - k - 1, t.top + 2):
        assert t.labn(z) == list(E.values()).count(z), (
            k,
            s,
            h,
            op,
            "L",
            z,
            t.labn(z),
            E,
            L,
        )
        assert t.count(z) == list(L.values()).count(z), (
            k,
            s,
            h,
            op,
            "C",
            z,
            t.count(z),
            E,
            L,
        )
    for _ in range(120):
        ee = E[rng.randrange(h)]
        j = rng.randrange(s)
        p = rng.randrange(k * h)
        actual = sum(int(a[c][j][0] * h + a[c][j][1] <= p) for c in E if E[c] == ee)
        got = t.G(ee, j, p)
        assert got == actual, (k, s, h, op, "g", ee, j, p, got, actual)
        ll = L[rng.randrange(s)]
        x = rng.randrange(h)
        v = rng.randrange(k)
        j = rng.randrange(-1, s + 1)
        actual = sum(
            int((u if op else k - 1 - u, r) <= (v, j))
            for w in L
            if L[w] == ll
            for X, u, r, c in inc[w]
            if x == X
        )
        got = t.CF(ll, x, v, j)
        assert got == actual, (k, s, h, op, "cf", ll, x, v, j, got, actual)
    return t


if __name__ == "__main__":
    for n in range(120):
        aa = rng.randrange(1, 40)
        bb = rng.randrange(1, 40)
        qq = rng.randrange(1, 40)
        m = moments(n, aa, bb, qq, 4)
        for p in range(5):
            for q in range(5 - p):
                assert m[p][q] == sum(
                    C(i, p) * C((aa * i + bb) // qq, q) for i in range(n)
                )
    for k in range(3, 8):
        count = 0
        for h in range(1, 11):
            for s in range(h + 1, k * h + 1):
                if (s, h) != admissible(k, s, h):
                    continue
                for op in (True, False):
                    tables(k, s, h, op)
                    count += 1
        print(k, count, flush=True)
    for s, h in [(21, 8), (55, 21), (144, 55), (377, 144), (89, 34)]:
        for op in (True, False):
            tables(3, s, h, op)
        print("large", s, h, flush=True)
