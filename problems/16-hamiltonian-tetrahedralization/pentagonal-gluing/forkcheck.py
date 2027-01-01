"""Independent check on the triangle dual by matching the unused links."""
from itertools import product

REQUESTS = set("01 02 03 04 12 13 14 23 24 34 "
               "0123 0312 0124 0412 0134 0413 0234 0423 1234 1423".split())
LEAF = set("01 12 23 34 04 0123 0134 0412 0423 1234".split())
FORK = REQUESTS - {"04", "13", "0124", "0234"}


def links(children):
    """Number P, S, C, B by residues modulo four within each octagon sector."""
    graph = {u: set() for u in range(32)}
    for p in range(0, 32, 4):
        for i, j in [(p, p+4), (p+3, p+7), (p, p+1),
                     (p+1, p+2), (p+1, p+6), (p+2, p+3)]:
            graph[i].add(j % 32)
            graph[j % 32].add(i)

    def open_rim(absent, neighbors, offset):
        assert len(neighbors) == 5
        for i in absent:
            del graph[i]
        for adj in graph.values():
            adj.difference_update(absent)
        for i, j in enumerate(neighbors):
            graph[j].add(32 + offset + i)

    open_rim([31, 3, 30, 2, 29], [7, 1, 28, 25, 27], 0)
    if children:
        for p, start in [(8, 5), (20, 10)]:
            open_rim([p-4, p, p-3, p+1, p+2],
                     [p-2, p+3, p+6, p+4, p-8], start)
    assert len(graph) == (17 if children else 27)
    assert all(len(adj) == 3 for adj in graph.values())
    return graph


def fragments(graph):
    """Every interior vertex leaves exactly one of its three links unused."""
    def run(todo, dead):
        if todo:
            i = min(todo)
            for j in graph[i]:
                if j in todo or j >= 32:
                    yield from run(todo - {i, j}, dead | {(i, j), (j, i)})
            return
        used = {i: [j for j in adj if (i, j) not in dead] for i, adj in graph.items()}
        ends = {j: i for i, adj in used.items() for j in adj if j >= 32}
        assert all(len(sides) == 2 for sides in used.values())
        pairs = {}
        for a, b in ends.items():
            if a in pairs:
                continue
            prev = a
            while b < 32:
                x, y = used.pop(b)
                prev, b = b, x if y == prev else y
            pairs[a] = b
            pairs[b] = a
        if not used:
            yield pairs

    yield from run(set(graph), set())


def port_pairs(mapping, start):
    return {t - start for t in mapping if start <= t < start + 5}


def matching(word, start):
    wires = {}
    for a, b in zip(word[::2], word[1::2]):
        i, j = int(a) + start, int(b) + start
        wires[i] = j
        wires[j] = i
    return wires


def trace(wires, remainder):
    segments = dict(wires)
    name = ""
    for a in range(32, 37):
        if a not in segments:
            continue
        t = a
        while True:
            end = segments.pop(t)
            assert segments.pop(end) == t
            if end < 37:
                break
            t = remainder[end]
        name += str(a - 32) + str(end - 32)
    return None if segments else name


def symmetries(records):
    def rename(word, s, e):
        def label(j):
            return str((s + e*int(j)) % 5)

        return "".join(sorted("".join(sorted(map(label, pair)))
                              for pair in zip(word[::2], word[1::2])))
    return {frozenset(rename(w, s, e) for w in records)
            for s, e in product(range(5), (-1, 1))}


def check():
    assert {trace(f, {}) for f in fragments(links(False))} == LEAF
    assert symmetries(LEAF) == {frozenset(LEAF)}
    steps = set()
    for cuts in fragments(links(True)):
        def possible(start):
            hits = port_pairs(cuts, start)
            return [w for w in REQUESTS if set(map(int, w)) == hits]

        for x, y in product(possible(37), possible(42)):
            out = trace(cuts, matching(x, 37) | matching(y, 42))
            if out:
                assert out in REQUESTS
                steps.add((x, y, out))
    assert len(steps) == 340 and len({(a, b) for a, b, w in steps}) == 183
    turns = list(symmetries(FORK)) + [REQUESTS]
    tables = [LEAF] + turns
    sizes = []
    for a, b in product(tables, repeat=2):
        got = {w for x, y, w in steps if x in a and y in b}
        assert got == (FORK if a == b == LEAF else REQUESTS)
        sizes.append(len(got))
    assert sizes == [16] + [20]*48
    print("Unused-link matchings verified", len(steps), "transitions and",
          len(sizes), "ordered table pairs.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    check()
