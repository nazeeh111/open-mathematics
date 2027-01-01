"""The thirteen-triangle disk and three repaired requests, including a double."""

import itertools
from collections import Counter

from example import edges, structure
from pentagon import graph_from_faces, one_question, questions, table

ordinary = [
    "bfg",
    "bgh",
    "bch",
    "chi",
    "cdi",
    "dij",
    "efl",
    "fgl",
    "glm",
    "ghm",
    "him",
    "ijm",
    "jlm",
]
box = "djle"
port = ["bc", "cd", "de", "ef", "bf"]
faces = dict(zip("ABCDEFGHIJKLMQ", ordinary + [box], strict=True))
certificates = [
    ((0, 2), "I", "CDEFQMLKJBAHGQ"),
    ((0, 2), "L", "CBAHGQMIJKDEFQ"),
    ((0, 2), "K", "CDEFLMIJBAHGQ"),
    ((0, 4, 1, 3), "M", "CBJIHA EDKLFQG"),
    ((0, 4, 1, 3), "L", "CDKJBA EFQMIHG"),
    ((0, 4, 1, 3), "J", "CBA EDKLFQMIHG"),
    ((1, 3), "M", "EDCBAHIJKLFQG"),
    ((1, 3), "L", "EFQMIJKDCBAHG"),
    ((1, 3), "J", "EFLKDCBAHIMQG"),
]


def verify_order(req, omit, rows):
    paths = rows.split()
    assert len(req) == 2 * len(paths)
    got = Counter("".join(paths))
    assert Counter({k: n for k, n in got.items() if k != "Q"}) == Counter(
        set(faces) - {omit, "Q"}
    )
    used = []
    around = list(map(frozenset, edges(box)))
    for idx, row in enumerate(paths):
        r = [port[req[2 * idx]]] + [faces[v] for v in row] + [port[req[2 * idx + 1]]]
        links = [frozenset(a) & frozenset(b) for a, b in itertools.pairwise(r)]
        assert all(len(e) == 2 for e in links)
        for t, name in enumerate(row):
            left, right = links[t : t + 2]
            assert left != right
            if name == "Q":
                used.append([around.index(left), around.index(right)])
    ends = [x for pair in used for x in pair]
    assert len(ends) == len(set(ends))
    assert len(used) == 1 or len(used) == 2 and (used[0][1] - used[0][0]) % 2


def verify():
    sites = "abcdefghijklm"
    full = list(ordinary)
    for word, w in [("bcdef", "a"), (box, "k")]:
        full += [f"{x}{y}{w}" for x, y in edges(word)]
    G = structure(
        len(sites),
        [tuple(sites.index(x) for x in t) for t in full],
        {sites.index("k")},
        0,
    )
    kept = "bcdefghijlm"
    H = graph_from_faces(
        len(kept), [tuple(kept.index(x) for x in t) for t in faces.values()]
    )
    wanted = {q[0] for q in questions()}
    unavailable = wanted - table(H)
    assert unavailable == {(0, 2), (1, 3), (0, 4, 1, 3)}
    print("Thirteen triangles, direct requests", len(wanted - unavailable))
    spokes = G[sites.index("m")]
    assert len(spokes) == 5
    for req in sorted(unavailable):
        support = set()
        for r, omit, rows in certificates:
            if req != r:
                continue
            verify_order(r, omit, rows)
            f = faces[omit]
            assert "m" in f
            support.update(sites.index(x) for x in f if x != "m")
            (query,) = [q for q in questions() if q[0] == req]
            assert one_question(H, query, [tuple(map(kept.index, f))])
        assert support == spokes
        print(req, "three alternatives cover all five spokes")


if __name__ == "__main__":
    verify()
