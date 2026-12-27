"""Test the graph reduction without enumerating meshes of the large output.

All port and edge incidences are derived from the triangles. For an
octahedral input, check the local equivalences, every choice of transitions,
the independent spanning-tree order and their expansions to full cycles
meeting every required tile.
"""
from collections import defaultdict
from itertools import combinations, product
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("enable assertions")

D = json.loads(Path(__file__).with_name("disk.json").read_text())
F = frozenset


def groups(edges):
    nbr = defaultdict(set)
    for a, b in edges:
        nbr[a].add(b)
        nbr[b].add(a)
    live = set(nbr)
    out = []
    while live:
        part = {live.pop()}
        todo = list(part)
        for v in todo:
            new = nbr[v] - part
            todo.extend(new)
            part.update(new)
        live -= part
        out.append(part)
    return out


def signatures(base, rung):
    """All boundary pairings of a visit cover with mandatory internal links."""
    nodes, ports, adj = base
    inside = set(nodes)
    links = adj + [(v, 10+i) for i, v in enumerate(ports)]
    result = set()
    for mask in range(1 << len(links)):
        use = [e for i, e in enumerate(links) if mask >> i & 1]
        if not all(r in use for r in rung):
            continue
        if any(sum(x in e for e in use) != 2 for x in inside):
            continue
        trace = [tuple(sorted(x-10 for x in p-inside)) for p in groups(use)]
        if all(len(t) == 2 for t in trace):
            result.add(tuple(sorted(trace)))
    return result


def local():
    old = (range(2), [0, 0, 1, 1], [(0, 1)])
    pair = (range(4), [0, 1, 3, 3], [(0, 1), (0, 2), (1, 2), (2, 3)])
    triple = (range(5), [0, 1, 3, 2], [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (4, 2)])
    for required in ([], [(0, 10)]):
        want = signatures(old, required)
        both = set().union(*(signatures(b, [(0, 1)] + required) for b in (pair, triple)))
        assert both == want
        print("boundary pairings", sorted(both))


def owners(tri):
    O = defaultdict(list)
    for i, t in tri.items():
        for e in combinations(t, 2):
            O[F(e)].append(i)
    assert all(len(row) == 2 for row in O.values())
    return O


def src():
    # The octahedron as a bipyramid on a four-cycle.
    faces = [(i, (i+1) % 4, p) for i in range(4) for p in (4, 5)]
    E = sorted({tuple(sorted(e)) for f in faces for e in combinations(f, 2)})
    assert len(E) == 12
    labels = {}

    def site(word):
        return labels.setdefault(word, len(labels))

    T, mid, links = {}, set(), {}
    for edge in E:
        even, odd = sorted([i for i, f in enumerate(faces) if set(edge) <= set(f)],
                           key=lambda i: (i//2 + i % 2) % 2)
        assert (even//2 + even % 2) % 2 == 0 and (odd//2 + odd % 2) % 2 == 1
        y, z = site(("face", even)), site(("face", odd))
        u, v = site(("u", edge)), site(("v", edge))
        for i in edge:
            x = site(("center", i))
            w, e, h = [site((t, edge, i)) for t in "weh"]
            for j, f in enumerate([(y, u, w), (u, v, w), (v, z, w), (z, w, e), (z, x, e),
                                   (x, e, h), (x, y, h), (y, h, w), (e, h, w)]):
                T[edge, i, j] = F(f)
            for a, b in ((0, 7), (2, 3), (5, 8)):
                mid.add(T[edge, i, a] & T[edge, i, b])
        links[edge] = [F((y, u)), F((u, v)), F((v, z))]
        mid.add(F((u, v)))
    owner = owners(T)
    rings = defaultdict(set)
    for e, ((a, i, j), (b, k, l)) in owner.items():
        if a != b and i == k:
            assert j in (4, 6) and l in (4, 6)
            rings[i].add(e)
            mid.add(e)
    assert sorted(map(len, rings.values())) == [4]*6
    assert len(mid) == 108 and len(T) == 216
    assert {x for e in mid for x in owner[e]} == set(T)
    return T, mid, links, rings, owner


def order(T, owner, selected, permitted, root, turn):
    # The selected sides must form one dual cycle, using the two marked sides.
    assert turn == {e for e in selected if e <= T[root]}
    links = [owner[e] for e in selected]
    deg = defaultdict(int)
    for a, b in links:
        deg[a] += 1
        deg[b] += 1
    assert all(k == 2 for k in deg.values())
    assert len(groups(links)) == 1
    assert all(len(t) == 3 for t in T.values())
    missing = set(T) - deg.keys()
    allowed = {u for e in permitted for u in owner[e]}
    assert len(allowed) == 2*len(permitted) and root not in allowed
    assert missing <= allowed and all(set(owner[e]) - missing for e in permitted)
    return len(missing)


def check_struct(T, L, root):
    # Verify the relative degree bound and that the simplices form a sphere.
    O = owners(T)
    assert len(set(T.values())) == len(T)
    V = set().union(*T.values())
    assert len(V) - len(O) + len(T) == 2
    link = defaultdict(list)
    for f in T.values():
        for i in f:
            link[i].append(tuple(f - {i}))
    assert all(len(groups(row)) == 1 for row in link.values())
    assert len(groups(O.keys())) == 1
    nbr = defaultdict(set)
    for a, b in O.keys() - L:
        nbr[a].add(b)
        nbr[b].add(a)
    available = [v for v in V - T[root] if len(nbr[v]) <= 3]
    while available:
        v = available.pop()
        V.remove(v)
        for x in nbr[v] & V:
            nbr[x].remove(v)
            if len(nbr[x]) == 3 and x not in T[root]:
                available.append(x)
    assert V == T[root]


def substitute(T, M, owner, ports, F0, take, turn, test_graph):
    """Substitute the two-terminal replacements and all nested marked disks."""
    out = {}
    selected = set(take)
    next_site = len(set().union(*T.values()))
    L, extra = set(), set()
    jobs = 0
    singles = 0

    def insert(a, b, c, release):
        # Require ab, assign c the label 8. Exactly two contacts must be used.
        nonlocal next_site, jobs
        jobs += 1
        mapping = {11: a, 13: b, 8: c}
        for v in range(23):
            if v not in mapping:
                mapping[v] = next_site
                next_site += 1

        def image(t):
            return F(mapping[x] for x in t)

        used = [F(e) for e in combinations((a, b, c), 2) if F(e) in selected]
        assert len(used) == 2
        corner, = used[0] & used[1]
        key = {a: "11", b: "13", c: "extra"}[corner]
        if key == "extra":
            assert release
            extra.add(image(D["extra"]))
        mask = D["masks"][key]
        L.update(map(image, D["hinges"]))
        local = {}
        for i, t in enumerate(D["triangles"]):
            if i == D["cap"]:
                continue
            for x, y in combinations(t, 2):
                e = image([x, y])
                if len(e & {a, b, c}) == 2:
                    assert (e in selected) == bool(((mask >> x) ^ (mask >> y)) & 1)
                elif ((mask >> x) ^ (mask >> y)) & 1:
                    selected.add(e)
            out[jobs, i] = image(t)
            local[i] = image(t)
        return jobs, local

    for e in sorted(M, key=sorted):
        i, j = owner[e]
        if F0 in (i, j):
            assert i not in ports and j not in ports
            out[i], out[j] = T[i], T[j]
            continue
        if j in ports:
            i, j = j, i
        assert j not in ports
        a, c = sorted(e)
        b, = T[i] - e
        x = next_site
        next_site += 1
        if i in ports and ports[i] != F((a, b)):
            a, c = c, a
        if i in ports:
            assert ports[i] == F((a, b))
        L.add(e)
        selected.add(F((b, x)))
        if F((a, b)) not in take:
            selected.add(F((a, x)))
        if F((b, c)) not in take:
            selected.add(F((c, x)))
        out[j] = T[j]
        out[i] = F((a, c, x))
        out["single", singles] = F((b, c, x))
        singles += 1
        r, patch = insert(b, x, a, False)
        if i in ports:
            t, = [i for i, tr in patch.items() if {a, b} <= tr]
            assert t in (14, 20, 23)
            y, = out.pop((r, t)) - {a, b}
            insert(a, b, y, True)
    assert jobs == 131 and singles == 107
    assert len(out) == 2*next_site-4
    if test_graph:
        check_struct(out, L, F0)
    missed = order(out, owners(out), selected, L | extra, F0, turn)
    return next_site, len(out), len(L), len(extra), missed


def main():
    local()
    T, M, links, rings, O = src()
    p = min(links)
    root = p, p[0], 1
    turn = {links[p][1], T[root] & T[p, p[0], 2]}
    ports = {}
    for e in links:
        ports[e, e[0], 0], ports[e, e[1], 2] = links[e][0], links[e][2]
    check_struct(T, M - {links[p][1]}, root)

    def follow(used, e, v, *strings):
        for seq in strings:
            for a, b in zip(seq, seq[1:]):
                side = T[e, v, int(a)] & T[e, v, int(b)]
                assert len(side) == 2 and side not in used
                used.add(side)

    tree = {p}
    W = set(p)
    while len(W) < 6:
        e = next(k for k in links if len(set(k) & W) == 1)
        W.update(e)
        tree.add(e)
    used = set().union(*rings.values())
    for e in links:
        if e in tree:
            used.update(links[e][:2])
        for v in e:
            if e in tree:
                follow(used, e, v, "076", "123854")
            else:
                follow(used, e, v, "670123854")
    order(T, O, used, set(), root, turn)
    out = substitute(T, M, O, ports, root, used, turn, True)
    assert out[3] == len(links)*2-len(tree)
    print("tree order, expanded sites, triangles, pairs, extra, omitted", out, flush=True)

    # At a vertex of the octahedron the selected rim edges pair the four
    # incident edges of the input in one of the two cyclic matchings.
    options = []
    for v in range(6):
        options.append([pair for pair in combinations(rings[v], 2)
                        if len({k for s in pair for k, _, _ in O[s]}) == 4])
        assert len(options[-1]) == 2
    trials = 0
    yes = 0
    for selected in product(*options):
        trials += 1
        rim = set().union(*selected)
        matching = [tuple(i[0] for i in O[s]) for s in rim]
        trails = groups(matching)
        used = rim | set().union(*links.values())
        picked = {(e, v): k for s in rim for e, v, k in O[s]}
        assert len(picked) == 24
        for e in links:
            a, c = e
            follow(used, e, a, "0783456" if picked[e, a] == 6 else "0765834", "12")
            follow(used, e, c, "01", "2345876" if picked[e, c] == 6 else "2387654")
        assert len(trails) == len(groups([O[s] for s in used]))
        if len(trails) == 1:
            yes += 1
            order(T, O, used, set(), root, turn)
            out = substitute(T, M, O, ports, root, used, turn, False)
            assert out[3] == 0
    assert (trials, yes) == (64, 16)
    print("octahedral choices, A-trails, expanded orders", trials, yes, yes+1)


if __name__ == "__main__":
    main()
