"""Erase the required tetrahedron by retriangulating the full edge star."""

import sys

from examples import assemble, encode, test_hull, verify
from routes import sorted_tuple
from surface import integer_sites, sphere


def circuit(faces, p, rim):
    adj = {}
    for t in faces:
        if p not in t:
            continue
        a, b = sorted(set(t) - {p})
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    x = [rim[2]]
    prev = rim[3]
    while x[-1] != rim[3]:
        (nxt,) = set(adj[x[-1]]) - {prev}
        prev = x[-1]
        x.append(nxt)
    assert len(x) == len(set(x)) == len(adj)
    return x


def remove(faces, x, det):
    """Check each strict exchange, including the final inverse flip."""
    p, q, a, u = 6, 0, x[0], x[-1]
    old = {sorted_tuple([q, *t]) for t in faces[:-5]}
    cells = old.copy()
    for j in range(1, len(x) - 2):
        b, c = x[j : j + 2]
        signs = [det(a, c, i, l) for i, l in ((q, p), (p, b), (b, q))]
        assert min(signs) > 0 or max(signs) < 0
        assert det(q, p, b, a) * det(q, p, b, c) < 0
        left = {sorted_tuple([q, p, b, z]) for z in (a, c)}
        assert left <= cells
        cells -= left
        assert all(not {a, c} <= set(t) for t in cells)
        cells.update(
            sorted_tuple(t) for t in ((q, a, b, c), (p, a, b, c), (q, p, a, c))
        )
    z = x[-2]
    assert det(a, z, u, p) * det(a, z, u, q) < 0
    left = {sorted_tuple(t) for t in ((q, p, a, z), (q, p, z, u), (q, p, a, u))}
    assert left <= cells
    cells -= left
    cells.update(sorted_tuple((v, a, z, u)) for v in (p, q))
    assert old - cells == {t for t in old if p in t}
    return cells


FIRST = (
    "l m E q0 p0 p1 p2 q2 q1 TUVRNMHIJFEDCGKLQPOSWaAB h B3 C3 S3 q3 p3 p4 q4 S4 C4 B4"
)
MIDDLE = (
    "l m FEDCGHIJNMLKOPQRVUTSWaAB h B3 C3 S3 q3 q2 q1 q0 p0 p1 p2 p3 p4 q4 S4 C4 B4"
)
LAST = "l m FEDCGHIJNMLKOPQRVUTSW q2 q1 q0 p0 p1 p2 p3 q3 S3 C3 aAB h B3"


def order(faces, x, modules):
    for j, local in enumerate(modules):

        def old(index):
            return sorted_tuple((0, *faces[index]))

        row = {
            "l": old(local["B", -1]),
            "m": old(local["C", -1]),
            "h": old(local["B", 0]),
            "E": old(1),
        }
        for key in "SCB":
            for h in (1, 2):
                if (key, h) in local:
                    row[key + str(h + 2)] = old(local[key, h])
        seq = FIRST if j == 0 else LAST if j == len(modules) - 1 else MIDDLE
        for token in seq.split():
            if token in row:
                yield row[token]
            elif token[0] in "pq":
                i = 1 + 5 * j + int(token[1])
                yield sorted_tuple((6 if token[0] == "p" else 0, x[0], x[i], x[i + 1]))
            else:
                for c in token:
                    yield old(local["ABCDEFGHIJKLMNOPQRSTUVWXYZa".index(c)])


def instance(k):
    faces, rim, modules, _ = sphere(k)
    points = integer_sites(k, faces, rim, True)
    det, vol = test_hull(points, faces)
    x = circuit(faces, 6, rim)
    assert len(x) == 5 * len(modules) + 1
    for j, a in enumerate(x):
        b = x[(j + 1) % len(x)]
        assert all(
            det(0, a, b, c) * det(0, a, b, 6) > 0 for c in x if c not in (a, b)
        ), (j, a, b)
    for z in range(len(points)):
        if z not in {0, 6, rim[2], rim[3]}:
            signs = [det(0, 6, i, j) for i, j in ((x[0], x[-1]), (x[-1], z), (z, x[0]))]
            assert min(signs) > 0 or max(signs) < 0
    cells = remove(faces, x, det)
    visits = list(order(faces, x, modules))
    assert len(visits) == len(cells) and set(visits) == cells
    rec = verify(faces, det, vol, visits, [], "release-star")
    kept, moves = assemble(k, faces, modules, det, "retain")
    retained = verify(faces, det, vol, kept, moves, "retain")
    rec.pop("flips")
    return {
        "vertices": points,
        "faces": faces,
        "contacts": faces[-5:],
        "sixfold_volume": vol,
        "fixed": sorted_tuple((0, *faces[2])),
        "edge": [0, 6],
        "link": x,
        "retain": retained,
        "omit": rec,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    if sys.argv[1:]:
        assert len(sys.argv) == 3 and sys.argv[1] == "--json"
        print(encode(instance(int(sys.argv[2]))), end="")
    else:
        for k in (1, 2, 3):
            obj = instance(k)
            print(
                "k",
                k,
                "sites",
                len(obj["vertices"]),
                "star",
                len(obj["link"]),
                "remaining visits",
                len(obj["omit"]["traversal"]),
                "minimum",
                obj["omit"]["minimum"],
                "sixfold volume",
                obj["sixfold_volume"],
                flush=True,
            )
