"""Bounds for the universal elementary relation kernel with bad fourth powers imposed."""

from pathlib import Path
import sys
from itertools import combinations_with_replacement

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "free-class-two"))
from compressed import decompose, I, mul


def insert(v, piv):
    while v and (p := piv.get(v.bit_length())) is not None:
        v ^= p
    if v:
        piv[v.bit_length()] = v


def main():
    size = 15360
    gens, G, ids = decompose(size)
    # Reuse independently verified four-point relation basis and quotient coordinates.
    import json

    rows = json.loads(
        (
            Path(__file__).resolve().parents[1]
            / "free-class-two"
            / f"linear-{size}.json"
        ).read_text()
    )
    r = {}
    for row in rows:
        insert(sum(1 << i for i in row), r)
    p = []
    D = 0
    rem = []
    for i in range(size):
        v = r.get(i + 1)
        if v is None:
            p.append(1 << D)
            D += 1
            rem.append(i)
        else:
            v ^= 1 << i
            z = 0
            while v:
                bit = v & -v
                z ^= p[bit.bit_length() - 1]
                v ^= bit
            p.append(z)
    assert D == 82
    right = [[ids[mul(v, s)] for s in gens] for v in G]
    paths = [None] * size
    paths[0] = 0
    lower = {}
    total = 0
    for k, g in enumerate(G):
        for j, t in enumerate(right[k]):
            w = paths[k] ^ (p[k] << (D * j))
            if paths[t] is None:
                paths[t] = w
            else:
                insert(w ^ paths[t], lower)
                total += 1
    print(
        f"Regular-module image dimension = {len(lower)}; ambient relation kernel dimension = {total}.",
        flush=True,
    )
    # Dual action of the eight translations (involutions) on Y*.
    operators = []
    for j in range(8):
        columns = [p[ids[mul((1 << j, I), G[i])]] ^ (1 << k) for k, i in enumerate(rem)]
        operators.append(
            [sum(((v >> a) & 1) << b for b, v in enumerate(columns)) for a in range(D)]
        )
    words = [list(combinations_with_replacement(range(8), i)) for i in range(4)]
    ranks = []
    for k in range(3):
        nxt = {w: i for i, w in enumerate(words[k + 1])}
        mat = {}
        for w in words[k]:
            positions = [D * nxt[tuple(sorted((*w, j)))] for j in range(8)]
            for i in range(D):
                insert(sum(operators[j][i] << positions[j] for j in range(8)), mat)
        ranks.append(len(mat))
    h0 = D - ranks[0]
    h1 = 8 * D - ranks[0] - ranks[1]
    h2 = 36 * D - ranks[1] - ranks[2]
    print(
        "Cochain differential ranks",
        ranks,
        "base H0,H1,H2 dimensions",
        [h0, h1, h2],
        flush=True,
    )
    c5 = mul(gens[1], gens[2])
    rank5 = {}
    for i, k in enumerate(rem):
        insert(p[ids[mul(c5, G[k])]] ^ (1 << i), rank5)
    m0 = D - len(rank5)
    print("order-five fixed space on Y*", m0, flush=True)
    from action import try_action, fixed_second

    h11, h15 = try_action(gens, G, ids, mul, p, rem, operators)
    print("H1(A5,H1(V,M))", h11, "C5-fixed H1(V,M)", h15, flush=True)
    boundary = 2 * (D - m0) - (m0 - 12) - h15
    assert boundary >= 0
    print(
        "Upper bound before final fixed differential",
        len(lower) + h11 + 7 * D + m0 - boundary,
    )
    sizes, ranks, actual = fixed_second(G, ids, mul, p, rem, words, c5, h15)
    print(
        "C5-fixed cochain dimensions",
        sizes,
        "differential ranks",
        ranks,
        "cohomology dimensions",
        actual,
        flush=True,
    )
    print("LHS upper bound", len(lower) + actual[2] + h11, flush=True)


if __name__ == "__main__":
    main()
