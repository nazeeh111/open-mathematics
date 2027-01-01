"""Cover requests at all triangular openings, including faces in a blue block."""

from collections import defaultdict
from itertools import product

from closure import minima
from profiles import TRI, I, P, bits, concat, enc, fuse, mirror, six


def relation(mode):
    """For each pair of singleton arm matchings and desired output, list partners."""
    if mode == "side":
        armlabels = ("abAcdu", "cdvefg", "efhabB")
        otherlabels = ("uvi", "ghj", "ijC")
    else:
        assert mode == "center"
        armlabels = ("abucdv", "cdwefz", "eftaby")
        otherlabels = ("uyA", "vwB", "ztC")
    result = {w: [[0] * 51 for _ in six] for w in TRI}
    choices = [list(zip(otherlabels, z)) for z in product(TRI, repeat=3)]
    left = defaultdict(list)
    for j, w in enumerate(six[1:], 1):
        left["".join(c for c in "01" if c in w)].append((j, w))

    def match(w):
        return left["".join(str(i) for i in range(2) if str(i + 3) in w)]

    for i, w in enumerate(six[1:], 1):
        for j, v in match(w):
            for k, u in match(v):
                if ("3" in u) != ("0" in w) or ("4" in u) != ("1" in w):
                    continue
                arms = tuple(zip(armlabels, (w, v, u)))
                for other in choices:
                    t = fuse("ABC", *arms, *other)
                    if t is not None:
                        assert t in TRI
                        result[t][i][j] |= 1 << k
    return result


def triangle_cases(mode, X, Y, Z):
    """Contract the large product one output at a time."""
    for t, r in relation(mode).items():
        rows = tuple([(j, m) for j, m in enumerate(row) if m] for row in r)
        tested = set()
        for y in Y:
            rhs = []
            for row in rows:
                v = 0
                for j, z in row:
                    if y >> j & 1:
                        v |= z
                rhs.append(v)
            for x in X:
                possible = 0
                for i in bits(x):
                    possible |= rhs[i]
                if possible not in tested:
                    assert all(possible & z for z in Z), (mode, t, x, y)
                    tested.add(possible)
    print(
        "Opening",
        mode,
        len(X),
        len(Y),
        len(Z),
        "products",
        len(X) * len(Y) * len(Z),
        flush=True,
    )


def aperture(arms, left=False, right=False):
    return minima(
        concat(concat(a, u), b)
        for u in arms
        for a in ([I, P] if left else [I])
        for b in ([I, P] if right else [I])
    )


def openings(peer, rows, pure):
    small = {2: peer.pure(2), **pure}

    def bare(w):
        return minima(rows[w] + [m for n, m in small.items() if n >= w])

    four = aperture(bare(4), True, True)
    low = bare(3)
    high = aperture(low, True, True)
    print("Bridge and red openings", len(low), len(high), len(four), flush=True)
    peer.openings(low, high, four)
    first = aperture(bare(2), True)
    triangle_cases("center", first, first, first)
    # At the exposed blue site the viewer's triangle makes its angle convex.
    # The three alternatives are precisely the sectors used in the proof.
    for n, request in [(3, "031245"), (4, "0412")]:
        q = peer.Patch((n,), "strip")
        for i in (3, 5, 7):
            assert request in q.table({i})
    enhanced = [
        m | enc(["031245"] if n == 3 else ["0412", "1345"] if n == 4 else [])
        for n, m in small.items()
    ]
    x = aperture(minima(enhanced + rows[2]), True)
    w = aperture(minima([mirror(m) for m in enhanced + rows[2]]), True)
    triangle_cases("side", x, first, w)
