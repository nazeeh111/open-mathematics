"""Complete local even span, before imposing any global change of lift."""

from itertools import combinations
from search import (
    Full,
    Local,
    reduce_binary,
    add,
    substitution,
    total,
    bits,
    square_tensor,
    mul,
)


def put(piv, v):
    v = reduce_binary(v, piv)
    if v:
        piv[v.bit_length()] = v


def quotient(piv, n):
    p = []
    sec = []
    for i in range(n):
        if i + 1 in piv:
            p.append(total(p[j] for j in bits(piv[i + 1] ^ (1 << i))))
        else:
            p.append(1 << len(sec))
            sec.append(i)
    return p, sec


def tensor_map(p):
    sq = [square_tensor(v) for v in p]
    cols = sq[:]
    for j in range(len(p)):
        for i in range(j):
            cols.append(sq[i] ^ sq[j] ^ square_tensor(p[i] ^ p[j]))
    return substitution(cols)


def intrinsic(L):
    n = L.n
    linear = {}
    odd = {}
    evens = {}
    count = 0
    for (a, b), src in L.seeds():
        count += 1
        put(linear, a & ((1 << n) - 1))
        while a and (r := odd.get(a.bit_length())) is not None:
            a, b = add((a, b), r)
        if a:
            odd[a.bit_length()] = a, b
            put(evens, a)
        else:
            put(evens, b)
    p, sec = quotient(linear, n)
    d = len(sec)

    def project(letters):
        return total(p[abs(i) - 1] for i in letters)

    prelim = {}
    inputs = [1 << i for i in range(d)] + [
        (1 << i) ^ (1 << j) for i, j in combinations(range(d), 2)
    ]
    for i, g in enumerate(L.group):
        if not L.bad(g):
            continue
        act_cols = [project(L.walk(i, L.loops[j])[1]) for j in sec]
        act = substitution(act_cols)
        assert all(act(p[j]) == project(L.walk(i, k)[1]) for j, k in enumerate(L.loops))
        if mul(g, g) == L.group[0]:
            offset = project(L.walk(0, L.paths[i] * 2)[1])
            for v in [0] + inputs:
                put(prelim, square_tensor(offset ^ v ^ act(v)))
        else:
            for v in inputs:
                y = v
                z = 0
                for _ in range(4):
                    z ^= square_tensor(y)
                    y = act(y)
                assert y == v
                put(prelim, z)
    phi = tensor_map(p)
    combined = prelim.copy()
    for v in evens.values():
        put(combined, phi(v))
    return (
        count,
        len(evens),
        d,
        d * (d + 1) // 2 - len(prelim),
        len(combined) - len(prelim),
        evens,
    )


def main():
    F = Full()
    cases = [
        ("xaad", F.B.word_at(1500)),
        ("xaad", "daxdaddxdaxa"),
        ("xaad", "addxaxdxdaax"),
        ("xaad", "aaddaxadaa"),
        ("xaad", "dxaxdxdxdad"),
        ("xaad", "daxddada"),
    ]
    for words in cases:
        L = Local(F, words)
        v = intrinsic(L)
        print(
            *words,
            "order",
            len(L.group),
            "seeds,even,elementary,prelim,mixed:",
            *v[:5],
            flush=True,
        )


if __name__ == "__main__":
    main()
