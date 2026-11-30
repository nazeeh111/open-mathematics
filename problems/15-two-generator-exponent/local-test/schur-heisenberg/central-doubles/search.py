"""Bounded, seeded search. Any emitted relation is replayed independently."""

from collections import Counter
from pathlib import Path
from random import Random
import json, sys
from build import Graph, add, negative, bits, I


def run(twist, det=1):
    base = Path(__file__).resolve().parent
    G = Graph(twist)
    rng = Random(2050)
    n = G.n
    N = len(G.reps)
    chosen = G.words[(64 + det, I, 0)]
    tw = chosen * 4
    target = G.walk(0, tw)
    even = {}
    espec = []
    main = []
    word_cache = {}

    def sift(piv, v, tag=0):
        while v and (r := piv.get(v.bit_length())) is not None:
            v ^= r[0]
            tag ^= r[1]
        return v, tag

    def even_put(v, desc):
        r, t = sift(even, v)
        if r:
            even[r.bit_length()] = r, t ^ (1 << len(espec))
            espec.append(desc)

    even_put(target[0], ("target", 0, chosen))
    for i in range(1, N):
        r = G.walk(i, tw)
        desc = ("fixed", i, chosen)
        main.append((add(r, negative(target)), desc))
        even_put(r[0], ("target", i, chosen))
    for k in range(18000):
        g = rng.choice(G.bad)
        i = rng.randrange(N)
        w = G.words[g]
        v = G.walk(i, w * 4)
        desc = ("bad", i, w)
        main.append((v, desc))
        even_put(v[0], desc)
    print("twist", twist, "doubled bad and target rank", len(even), flush=True)
    # Every identity word evaluates in M. Its doubles at any two vertices agree.
    for k in range(18000):
        g = rng.choice(G.G)
        j = rng.randrange(3)
        i = rng.randrange(1, N)
        w = G.null_word(g, j)
        if w not in word_cache:
            word_cache[w] = G.walk(0, w)[0]
        even_put(word_cache[w] ^ G.walk(i, w)[0], ("central", i, w))
    print("sampled even rank", len(even), "high dimension", n - len(even), flush=True)
    p = []
    rem = []
    sections = []
    for i in range(n):
        row = even.get(i + 1)
        if row:
            x = 0
            for j in bits(row[0] ^ (1 << i)):
                x ^= p[j]
        else:
            x = 1 << len(rem)
            rem.append(i)
        p.append(x)
    # For each remaining high coordinate, save the support of its binary
    # linear functional on all raw chord coordinates (an integral lift).
    look = [[] for _ in rem]
    for i, x in enumerate(p):
        for j in bits(x):
            look[j].append(i)
    sections = [sum(1 << i for i in rr) for rr in look]

    def encode(v):
        a, b = v
        z = 0
        for j, l in enumerate(sections):
            c = (a & l).bit_count() + 2 * (b & l).bit_count()
            assert c % 2 == 0
            if c & 2:
                z |= 1 << rem[j]
        for i in rem:
            a &= ~(1 << i)
        return a | z

    t = encode(target)
    piv = {}
    mspec = []
    for v, desc in main:
        r, tr = sift(piv, encode(v))
        if r:
            piv[r.bit_length()] = r, tr ^ (1 << len(mspec))
            mspec.append((v, desc))
    res, tr = sift(piv, t)
    print(
        "compressed field rank",
        len(piv),
        "target residual",
        res.bit_count(),
        flush=True,
    )
    if res:
        return
    # Recover an explicit Z/4 word equality. The quotient computation uses
    # F2, so coefficients 1 and -1 both represent a low bit; the even residual
    # is corrected with the actual stored doubled-law basis.
    out = Counter()
    paired = Counter()

    def emit(k, desc):
        kind, i, w = desc
        u = G.words[G.reps[i]]
        if kind == "fixed":
            out[u, w] += k
            out["", w] -= k
        elif kind == "central":
            assert k == 2
            paired[u, w] += 1
        else:
            out[u, w] += k

    v = target
    emit(1, ("target", 0, chosen))
    for i in bits(tr):
        row, desc = mspec[i]
        v = add(v, row)
        emit(1, desc)
    assert not v[0]
    r, tr = sift(even, v[1])
    assert not r
    for i in bits(tr):
        emit(2, espec[i])
    data = {
        "target_word": chosen,
        "fourth": sorted([c % 4, u, w] for (u, w), c in out.items() if c % 4),
        "doubled_identity": sorted([u, w] for (u, w), c in paired.items() if c % 2),
    }
    if det == 1:
        data.pop("target_word")
    f = base / (
        f"dependence-{twist}.json" if det == 1 else f"dependence-{twist}-det{det}.json"
    )
    f.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print("certificate sizes", {k: len(v) for k, v in data.items()}, flush=True)


if __name__ == "__main__":
    run(int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 1)
