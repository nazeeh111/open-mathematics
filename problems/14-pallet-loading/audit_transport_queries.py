"""Compare the cached-loop reader with geometric tile detours."""

from collections import Counter
from random import Random

from replay_transport import cases, fullgraph, mult, normalword, path4
from transport_graph import instance
from transport_normal import search, word
from transport_queries import Transport


def check(ok):
    if not ok:
        raise ArithmeticError("query replay failed")


def run():
    counts = Counter()
    rng = Random(401)
    for W, H, a, b, T in cases():
        holes, data = Transport.encode(W, H, a, b, T)
        read = Transport(W, H, a, b, holes, data)
        geom = {}
        for d in (a, b):
            graph, _, _, _, _, N, _ = instance(W, H, a, b, T, d)
            M = fullgraph(graph, d)
            geom[d] = M, search(M), N
        ends = [(x, 0) for x in range(W + 1)] + [(W, H), (0, H)]
        ends.extend(
            (x + i, y + j)
            for x, y in holes
            for i, j in ((0, 0), (0, 1), (1, 0), (1, 1))
        )
        paths = []
        for _ in range(16):
            p, r = rng.choice(ends), rng.choice(ends)
            x = rng.randrange(W + 1)
            y = rng.randrange(H + 1)
            paths.append([p, (x, p[1]), (x, y), (r[0], y), r])
        for x, y in holes:
            paths.append([(x, y), (x, y + 1), (x + 1, y + 1), (x + 1, y), (x, y)])
        for path in paths:
            ans = read.query(path)
            rev = read.query(path[::-1])
            for d in (a, b):
                # The unsimplified graph fixes every actual skeleton vertex.
                M, db, N = geom[d]
                seq = normalword(word(path4(path), db, M, d, N), d, a * b // d)
                expected = mult(d, ((0, -path[0][0]),), seq, ((0, path[-1][0]),))
                check(ans[d] == expected and mult(d, ans[d], rev[d]) == ())
                counts["groups checked"] += 1
            counts["queries"] += 1
        for path in [[], [(-1, 0), (W, H)], [(0, 0), (W, H)]]:
            try:
                read.query(path)
            except ValueError:
                counts["invalid queries"] += 1
            else:
                raise ArithmeticError()
    print(dict(counts))
    print("PASS")


if __name__ == "__main__":
    run()
