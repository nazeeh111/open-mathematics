"""The 14-site instance. No graph catalogue or floating-point test is used."""

from collections import Counter
from itertools import combinations, pairwise

from pentagon import graph_from_faces, one_question, questions, table

ordinary = ["bfg", "bgh", "cdj", "djk", "dek", "fgm", "gmn", "ghn", "hjn", "jkn", "kmn"]
boxes = ["bhjc", "ekmf"]
rim = "bcdef"
all_sites = "abcdefghijklmn"
kept = "bcdefghjkmn"
points = dict(
    zip(
        all_sites,
        [
            (20, 10, -7),
            (14, 14, -8),
            (13, 8, -6),
            (22, 5, -5),
            (29, 8, -6),
            (22, 14, -8),
            (13, 24, -7),
            (7, 20, -6),
            (8, 11, -6),
            (0, 0, 0),
            (50, 0, 0),
            (31, 11, -6),
            (23, 20, -6),
            (0, 50, 0),
        ],
        strict=True,
    )
)


def edges(word):
    return list(zip(word, word[1:] + word[:1]))


def det(a, b, c, d):
    u, v, w = [[i - j for i, j in zip(points[s], points[a])] for s in [b, c, d]]
    return sum(u[i] * (v[i - 2] * w[i - 1] - v[i - 1] * w[i - 2]) for i in range(3))


def structure(n, F, virtual, cap):
    """Verify the combinatorial hypotheses for an augmented pentagon."""
    claimed = {frozenset(t) for t in F}
    assert len(F) == len(claimed) == 2 * n - 4
    links = [[] for _ in range(n)]
    inc = Counter()
    for tri in F:
        for i, j in edges(tri):
            inc[frozenset((i, j))] += 1
            (k,) = set(tri) - {i, j}
            links[k].append((i, j))
    assert set(inc.values()) == {2}
    G = graph_from_faces(n, F)
    assert len(G[cap]) == 5
    assert all(not (v in G[cap] or G[v] & virtual) for v in virtual)
    reached = [cap]
    for i in reached:
        reached.extend(sorted(G[i] - set(reached)))
    assert len(reached) == n
    quads = {frozenset(G[v]) for v in virtual}
    for i in range(n):
        assert len(G[i]) >= 5 if i not in virtual else len(G[i]) == 4
        # The link of i must be a single cycle.
        adj = {v: set() for v in G[i]}
        for u, v in links[i]:
            adj[u].add(v)
            adj[v].add(u)
        assert all(len(t) == 2 for t in adj.values())
        seen = [next(iter(G[i]))]
        for v in seen:
            seen.extend(sorted(adj[v] - set(seen)))
        assert set(seen) == G[i]
        for x, y in combinations(G[i], 2):
            if y in G[x]:
                assert frozenset((i, x, y)) in claimed
            else:
                for j in (G[x] & G[y]) - (G[i] | {i}):
                    assert frozenset((i, x, y, j)) in quads
    return G


def graph_case():
    faces = [tuple(kept.index(u) for u in t) for t in ordinary + boxes]
    H = graph_from_faces(len(kept), faces)
    wants = list(questions())
    assert len({q[0] for q in wants}) == 20
    assert {q[0] for q in wants} - table(H) == {(0, 3)}
    (query,) = [q for q in wants if q[0] == (0, 3)]
    options = {
        ordinary[i] for i, f in enumerate(faces[:11]) if one_question(H, query, [f])
    }
    assert options == {"dek", "bfg", "gmn", "jkn", "cdj", "ghn"}
    print("Nineteen direct requests. Single omissions for 03", sorted(options))
    return H


def geometry(flat=False):
    points["g"] = (10, 26, -6) if flat else (13, 24, -7)
    F = list(ordinary)
    for word, center in zip(boxes + [rim], "ila"):
        F.extend("".join(sorted((x, y, center))) for x, y in edges(word))
    F = sorted(F)
    idx = all_sites.index
    structure(
        len(points), [tuple(idx(x) for x in t) for t in F], {idx(x) for x in "il"}, 0
    )
    hull = set()
    for a, b, c in combinations(points, 3):
        signs = [det(a, b, c, x) for x in points if x not in {a, b, c}]
        if min(signs) < 0 < max(signs):
            continue
        facet = {x for x in points if det(a, b, c, x) == 0}
        hull.add("".join(sorted(facet)))
    folded = {"fgm", "gmn"}
    if flat:
        assert hull == (set(F) - folded) | {"fgmn"}
        assert [abs(det(*s)) for s in ("afgm", "agmn", "agfn", "amfn")] == [
            212,
            636,
            424,
            424,
        ]
        assert det(*"fgmn") == 0
    else:
        assert sorted(hull) == F
    boundary = set(map(frozenset, F))
    far = [t for t in F if "a" not in t]
    old = [frozenset("a" + t) for t in far]
    volume = sum(abs(det(*t, "j")) for t in F)
    assert volume == (28924 if flat else 29260)

    def mesh(cells):
        inc = {}
        for t in cells:
            assert len(t) == 4 and det(*t)
            for f in combinations(t, 3):
                (tip,) = t - set(f)
                inc.setdefault(frozenset(f), []).append(tip)
        assert all(1 <= len(L) <= 2 for L in inc.values())
        for f, op in inc.items():
            if len(op) == 2:
                assert det(*f, op[0]) * det(*f, op[1]) < 0
        actual = {f for f, op in inc.items() if len(op) == 1}
        if actual != boundary:
            assert flat
            assert actual == set(map(frozenset, (set(F) - folded) | {"fgn", "fmn"}))
        assert sum(abs(det(*t)) for t in cells) == volume

    mesh(old)
    print(
        "Supporting facets",
        len(hull),
        "coned cells",
        len(old),
        "sixfold volume",
        volume,
    )
    P, Q = 11, 12
    routes = {
        0: [P, 1, 7, 6, 5, Q, 10, 9, 8, P, 2, 3, 4, Q],
        6: [P, 2, 3, 4, Q, 10, 9, 8, 7, 1, 0, 5, Q],
        7: [P, 1, 0, 5, 6, 10, 9, 8, P, 2, 3, 4, Q],
    }

    def passage(w, s, t):
        sides = [frozenset(e) for e in edges(w)]
        i, j = sides.index(s), sides.index(t)
        if i == (j + 1) % 4:
            return [i, (i + 1) % 4, (i + 2) % 4, j]
        assert j == (i + 1) % 4
        return [i, (i - 1) % 4, (i - 2) % 4, j]

    faces = ordinary + boxes
    paths = {}
    for miss, seq in routes.items():
        assert Counter(seq[i] for i in range(len(seq)) if seq[i] < 11) == Counter(
            set(range(11)) - {miss}
        )
        walk = []
        for j, i in enumerate(seq):
            if i < 11:
                walk.append(frozenset(faces[i]))
                continue
            w = faces[i]
            prev = set(faces[seq[j - 1]]) if j else set("bc")
            nxt = set(faces[seq[j + 1]]) if j + 1 < len(seq) else set("ef")
            s, t = frozenset(w) & prev, frozenset(w) & nxt
            assert len(s) == len(t) == 2
            if seq.count(i) == 1:
                choices = passage(w, s, t)
            else:
                choices = [list(map(frozenset, edges(w))).index(e) for e in (s, t)]
            walk.extend(frozenset((*edges(w)[k], "il"[i - 11])) for k in choices)
        assert len(walk) == 18 and set(walk) == set(map(frozenset, far)) - {
            frozenset(faces[miss])
        }
        assert set("bc") <= walk[0] and set("ef") <= walk[-1]
        assert all(len(s & t) == 2 for s, t in pairwise(walk))
        paths[miss] = walk
    return paths, old, mesh


def old_and_new(flat=False):
    paths, old, mesh = geometry(flat)
    ports = [frozenset(("a", x, y)) for x, y in edges(rim)]

    def route(cells):
        owners = []
        for p in ports:
            (where,) = [i for i, c in enumerate(cells) if p < c]
            owners.append(where)
        adj = [[j for j, b in enumerate(cells) if len(a & b) == 3] for a in cells]

        def solve(req):
            def extend(u, start, left):
                if u == owners[req[start + 1]]:
                    if start + 2 < len(req):
                        v = owners[req[start + 2]]
                        if v not in left:
                            return None
                        z = extend(v, start + 2, left - {v})
                        return [[u]] + z if z else None
                    return [[u]] if not left else None
                for v in adj[u]:
                    if v in left:
                        z = extend(v, start, left - {v})
                        if z:
                            return [[u] + z[0]] + z[1:]
                return None

            first = owners[req[0]]
            ans = extend(first, 0, set(range(len(cells))) - {first})
            if not ans:
                return False
            assert Counter(i for row in ans for i in row) == Counter(range(len(cells)))
            assert [owners[i] for i in req] == [
                j for row in ans for j in (row[0], row[-1])
            ]
            assert all(
                len(cells[x] & cells[y]) == 3 for row in ans for x, y in pairwise(row)
            )
            return True

        return {req for req, _, _ in questions() if not solve(req)}

    missing = route(old)
    print("Unmodified cone missing", sorted(missing))
    assert missing == {(0, 3), (1, 2)}
    for i, walk in paths.items():
        gap = frozenset(ordinary[i])
        for edge in ["bg", "fg", "gm", "gn", "gh"]:
            if not set(edge) <= gap:
                continue
            (other,) = [t for t in walk if set(edge) <= t]
            a, b = edge
            (x,) = other - gap
            (y,) = gap - other
            assert det("a", a, b, x) * det("a", a, b, y) < 0
            assert det("a", x, y, a) * det("a", x, y, b) < 0
            fresh = [frozenset((x, y, "a", a)), frozenset((x, y, "a", b))]
            if det(a, b, x, y):
                fresh.insert(1, frozenset((x, y, a, b)))
            else:
                assert flat and edge == "gm" and {x, y} == {"f", "n"}
            cells = [frozenset(("a", *t)) for t in walk]
            j = walk.index(other)
            if len(cells[j - 1] & fresh[0]) != 3:
                fresh.reverse()
            cells[j : j + 1] = fresh
            mesh(cells)
            assert len(cells) == (19 if flat and edge == "gm" else 20)
            assert ports[0] < cells[0] and ports[3] < cells[-1]
            assert all(len(a & b) == 3 for a, b in pairwise(cells))
            if i == 6 and edge == "gm":
                residual = route(cells)
                assert not missing & residual
                if flat:
                    assert residual == {(0, 1), (0, 4)}
                print("Second mesh missing", sorted(residual))
    print("All single substitutions in the printed three rows checked.")


if __name__ == "__main__":
    graph_case()
    old_and_new()
    old_and_new(flat=True)
