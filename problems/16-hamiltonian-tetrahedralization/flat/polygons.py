"""All nonsimplicial boundary patterns for the local four-contact tests."""

import argparse
from collections import Counter
from copy import copy
from itertools import combinations

from certificate import NAME, word
from check import fillings, graph
from windows import (
    HERE,
    Window,
    boundary,
    check_route,
    rows,
    sign_of_order,
    windows,
    words,
)


def hcycle(g):
    start = len(g) - 1

    def step(i, unused):
        if not unused:
            return [i] if start in g[i] else None
        for j in sorted(g[i] & unused):
            rest = step(j, unused - {j})
            if rest:
                return [i] + rest
        return None

    return step(start, set(range(start)))


def row(t):
    return " ".join(map(word, t))


def options(w):
    """Merge unmarked neighboring boundary triangles in all possible ways."""
    B = set(w.wall) - set(w.marks)
    edges = [(s, t) for s, t in combinations(sorted(B), 2) if len(set(s) & set(t)) == 2]
    for k in range(1, len(edges) + 1):
        for sel in combinations(edges, k):
            D = {t: t for t in B}
            for s, t in sel:
                x, y = D[s], D[t]
                D = {a: (x if b == y else b) for a, b in D.items()}
            if any((D[x] == D[y]) != ((x, y) in sel) for x, y in edges):
                continue
            faces = []
            for y in set(D.values()):
                G = [f for f in D if D[f] == y]
                V = sorted(set().union(*G))
                if len(G) != len(V) - 2:
                    break
                faces.append(V)
            else:
                if any(
                    len(set(x) & set(y)) >= 3
                    for x, y in combinations(faces + list(w.marks), 2)
                ):
                    continue
                Z = {t for x in faces for t in combinations(x, 4)}
                if Z.intersection(w.cells):
                    continue
                facets = tuple(sorted(tuple(x) for x in faces if len(x) > 3))
                yield Window(
                    w.label,
                    w.cells,
                    tuple(sorted(set(w.flat) | Z)),
                    w.marks,
                    {},
                    facets,
                )


def ways(w, flats):
    """Every triangulation of each nonsimplicial facet, with its orientation."""

    def triang(L):
        if len(L) < 3:
            yield {}
            return
        for i in range(1, len(L) - 1):
            t = L[0], L[i], L[-1]
            for u in triang(L[: i + 1]):
                for v in triang(L[i:]):
                    yield {**u, **v, tuple(sorted(t)): sign_of_order(t)}

    SS = [w.wall]
    for flat in flats:
        av = set(flat)
        link = {}
        for f, d in sorted(w.wall.items()):
            if av >= set(f):
                a, b, c = f if d == 1 else f[::-1]
                for x, y in [(a, b), (b, c), (c, a)]:
                    if (y, x) in link:
                        del link[y, x]
                    else:
                        link[x, y] = True
        nxt = {i: j for i, j in link}
        L = [flat[0]]
        while len(L) < len(flat):
            L.append(nxt[L[-1]])
        assert nxt[L[-1]] == L[0] and set(L) == av
        SS = [
            {**{f: d for f, d in s.items() if not av >= set(f)}, **b}
            for s in SS
            for b in triang(L)
        ]
    for S in SS:
        assert len(S) == len(w.wall)
        z = copy(w)
        z.wall = S
        yield z


def find(original, flats, D):
    strict = {t: v if len(v) == 1 else (0,) for t, v in D.items()}
    for w in ways(original, flats):
        for cells in fillings(w, strict):
            cyc = hcycle(graph(cells, w.marks))
            if cyc:
                B = cyc.index(len(cells))
                p, q = [
                    [cells[i][0] for i in r] for r in (cyc[1:B][::-1], cyc[B + 1 :])
                ]
                if not set(w.marks[0]) <= set(p[0]):
                    p, q = q, p
                check_route(w, D, p, q)
                return tuple(p), tuple(q)


def lean_line(w, D, log, p, q):
    trees = " ".join(NAME[s,] + word(t) for t, s in sorted(w.tree.items()))
    masks = " ".join(str(sum(1 << i for i in g)) for g in w.polygons)
    final = "".join(NAME[D[t]] for t in w.quads)
    proof = " ".join(NAME[v] + word(t) + "@" + word(labs) for t, v, labs in log)
    return " | ".join(
        [
            w.label,
            trees,
            row(w.flat),
            row(w.marks),
            ".",
            proof or ".",
            final,
            row(p),
            row(q),
            masks,
        ]
    )


def main(write):
    inputs = windows()
    if not write:
        source = iter(rows("polygons.txt"))
    seen = set()
    store = []
    lean = []
    total = Counter()
    for key, original in inputs.items():
        tried = valid = 0
        for w in options(original):
            tried += 1
            ident = w.label, w.polygons
            assert ident not in seen
            seen.add(ident)
            D, log = w.propagate({}, detect_empty=True)
            if D is None:
                continue
            valid += 1
            if write:
                p, q = find(w, w.polygons, D)
            else:
                k, f, a, b = next(source)
                assert (k, words(f)) == ident
                p, q = words(a), words(b)
            assert all(len(D[c]) == 1 and D[c][0] for c in p + q)
            wall = boundary((c, D[c][0]) for c in p + q)
            new = next(alt for alt in ways(w, w.polygons) if alt.wall == wall)
            check_route(new, D, p, q)
            store.append(" | ".join([key, row(w.polygons), row(p), row(q)]))
            lean.append(lean_line(w, D, log, p, q))
        print(key, tried, "patterns,", valid, "switches", flush=True)
        total.update({"patterns": tried, "switches": valid})
    if not write:
        assert next(source, None) is None
    for name, lines in [("polygons.txt", store), ("boundary-kernel.txt", lean)]:
        path = HERE / name
        data = "".join(x + "\n" for x in lines)
        if write:
            path.write_text(data, encoding="ascii")
        assert path.read_text(encoding="ascii") == data
    print(dict(total))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    args = argparse.ArgumentParser()
    args.add_argument("--write", action="store_true")
    main(args.parse_args().write)
