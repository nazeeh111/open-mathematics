"""Check the simultaneous operations by constructing actual batches.

This is an example checker. The color and matching searches are not
used to prove their existence on unbounded inputs.
"""
from family import verify
from local import cone, cell, hull, mesh, neighbors
from witness import witness


def coloring(G, k):
    choices = {}

    def extend():
        if len(choices) == len(G):
            return True
        allowed = {i: set(range(k))-{choices[j] for j in G[i] if j in choices}
                   for i in G if i not in choices}
        v = min(allowed, key=lambda i: (len(allowed[i]), -len(G[i]), i))
        for value in sorted(allowed[v]):
            choices[v] = value
            if extend():
                return True
            choices.pop(v)
        return False

    assert extend()
    assert all(choices[v] != choices[w] for v in G for w in G[v])
    return choices


def plan(P, faces, adj, cells):
    graph = neighbors(t[1:] for t in cells)
    colors = coloring(graph, 4)
    requests = [witness(P, adj, cells, x, details=True) for x in sorted(graph)]
    assert all(isinstance(item, dict) for item in requests)
    pending, normal = {}, []
    for r in requests:
        if r["prep"] is None:
            normal.append(r)
            continue
        x = r["x"]
        pending[x] = {}
        for e in r["alternatives"]:
            u, = [i for i, f in enumerate(faces) if x not in f and set(e) <= set(f)]
            assert len(faces[u]) >= 4 and u not in pending[x]
            pending[x][u] = e
        assert len(pending[x]) == len(graph[x])
    assignment = {}

    def assign(x, used):
        for f in pending[x]:
            if f in used:
                continue
            used.add(f)
            if f not in assignment or assign(assignment[f], used):
                assignment[f] = x
                return True
        return False

    for x in pending:
        assert assign(x, set())
    assert len(assignment) == len(pending) and set(assignment.values()) == set(pending)
    aligned = [r for r in normal if r["pivot"] is not None]
    keys = {(r["pivot"], cell(r["x"], r["other"])) for r in aligned}
    conflict = {i: {j for j in keys if i != j and (i[0] == j[0] or j[0] in graph[i[0]])}
                for i in keys}
    acolors = coloring(conflict, 3)
    classes = [[] for i in range(6)]
    for r in normal:
        if r["pivot"] is None:
            u, v = r["edge"]
            code = colors[u] ^ colors[v]
            assert 1 <= code <= 3
            classes[code-1].append(r)
        else:
            code = acolors[(r["pivot"], cell(r["x"], r["other"]))]
            classes[3+code].append(r)
    hard = []
    for f, x in assignment.items():
        r = witness(P, adj, cells, x, details=True, use_edge=pending[x][f])
        assert all(not s["changed"] & r["changed"] for s in hard)
        hard.append(r)
        avail = [i for i in (3, 4, 5)
                 if not any(s["changed"] & r["changed"] for s in classes[i])]
        assert avail
        classes[avail[0]].append(r)
    return classes, hard


def check_group(P, faces, volume, cells, requests):
    initial = neighbors(cells)
    current = set(cells)
    used, seen = set(), {}
    for r in requests:
        changed = r["changed"]
        if changed in seen:
            assert r["final"] == seen[changed]
            continue
        assert not used & changed
        used.update(changed)
        seen[changed] = r["final"]
        deleted, new = r["prep"][:2] if r["prep"] else (changed, r["final"])
        assert deleted <= current and not (new & current)
        current.difference_update(deleted)
        current.update(new)
    mesh(P, faces, volume, current)
    changed = neighbors(current)
    immediate = set()
    for r in requests:
        u, v = r["prep"][2:] if r["prep"] else (r["x"], r["other"])
        assert v not in initial[u] and v in changed[u]
        assert u not in immediate
        immediate.add(u)
    for r in requests:
        if r["prep"]:
            deleted, new, _, _ = r["prep"]
            gone = r["changed"]-deleted | (new-r["final"])
            gained = r["final"]-new
            assert gone <= current and not (gained & current)
            current.difference_update(gone)
            current.update(gained)
    mesh(P, faces, volume, current)
    final = neighbors(current)
    for r in requests:
        assert r["other"] not in initial[r["x"]] and r["other"] in final[r["x"]]


def run(m):
    P, faces, _, ways = verify(m)
    volume, adj = hull(P, faces)
    for name, order in (("initial", ways[0]), ("after diagonal changes", ways[2])):
        cells = set(order)
        assert all(0 in c for c in cells)
        classes, hard = plan(P, faces, adj, cells)
        check_group(P, faces, volume, cells, hard)
        for group in classes:
            check_group(P, faces, volume, cells, group)
        assert sum(map(len, classes)) == len(P)-1
        assert max(map(len, classes))*6 >= len(P)-1
        print(name, "exceptional sites", len(hard), "groups", [len(g) for g in classes])
    # Use the same vertex order on all facets, for each apex and each target.
    number = 0
    for apex in range(len(P)):
        ids = list(range(len(P)))
        ids[apex], ids[0] = ids[0], ids[apex]
        pp = [P[i] for i in ids]
        aa = {ids[i]: {ids[v] for v in adj[i]} for i in adj}
        pulled = set()
        for f in faces:
            if apex in f:
                continue
            j = f.index(min(f))
            row = [ids[i] for i in f[j:]+f[:j]]
            pulled.update(cone((row[0], a, b)) for a, b in zip(row[1:], row[2:]))
        for x in range(1, len(P)):
            assert witness(pp, aa, pulled, x) in {"all", "strict", "flat", "align"}
            number += 1
    print(number, "common-order requests")


if __name__ == "__main__":
    run(1)
    run(2)
