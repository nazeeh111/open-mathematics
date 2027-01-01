"""Independent finite examples for Five tree deletions in a pentagonal disk.

One angular orientation is found by unit-capacity matching.  All subsequent
checks use the actual triangle incidences, including at degree-four sites.
Run with Python 3.10 or later, without -O.  No third-party packages.
"""

from collections import Counter, defaultdict
from itertools import combinations, pairwise, product
from random import Random

RIM = tuple(range(5))


def sides(cycle):
    return tuple(zip(cycle, cycle[1:] + cycle[:1]))


def pair(x, y):
    return (min(x, y), max(x, y))


def graph(faces):
    incident = {}
    for f in faces:
        for a, b in sides(f):
            assert (a, b) not in incident
            incident[a, b] = f
    assert {e for e in incident if e[::-1] not in incident} == set(sides(RIM))
    return incident


def stellate(faces):
    next_site = 1 + max(v for f in faces for v in f)
    centers = {}
    out = []
    for f in faces:
        if len(f) == 3:
            out.append(f)
        else:
            assert len(f) == 4
            centers[f] = x = next_site + len(centers)
            out.extend((a, b, x) for a, b in sides(f))
    graph(out)
    return out, centers


def core(faces):
    """Test degrees, all triangles, and all chordless four-cycles after capping."""
    tris, virtual = stellate(faces)
    sphere = tris + [(b, a, -1) for a, b in sides(RIM)]
    fac = set(map(frozenset, sphere))
    adj = defaultdict(set)
    for t in sphere:
        for u, v in sides(t):
            adj[u].add(v)
    links = {frozenset(f) for f in virtual}
    assert set(virtual.values()) == {x for x, d in adj.items() if len(d) == 4}
    for u, nb in adj.items():
        assert len(nb) >= 4
        for v, w in combinations(nb, 2):
            if w in adj[v]:
                assert frozenset((u, v, w)) in fac
            else:
                for z in (adj[v] & adj[w]) - nb - {u}:
                    assert frozenset((u, v, w, z)) in links


def angular(faces, seed):
    """Split the weights of auxiliary edges into unit slots.

    Omit the constraints on outward weights at the rim.  Only the
    prescribed sums at inner vertices and auxiliary nodes are needed.
    """
    inc = graph(faces)
    inner = {e for e in inc if e[::-1] in inc and e[0] < e[1]}
    special = {e for e in inner if len(inc[e]) == len(inc[e[::-1]]) == 3}
    old = {x for f in faces for x in f}
    quota = {v: 5 for v in old - set(RIM)}
    slots = []

    def connect(a, b, k=1):
        slots.extend([(a, b)] * k)

    for e in sorted(inner):
        if e in special:
            quota[e] = 1
            for y in (*e, inc[e], inc[e[::-1]]):
                connect(e, y)
        elif len(inc[e]) == len(inc[e[::-1]]) == 4:
            connect(*e)
    for f in faces:
        quota[f] = 5 - len(f)
        for v in f:
            cap = quota[f] - sum(v in e and pair(*e) in special for e in sides(f))
            connect(f, v, cap)
    eligible = defaultdict(list)
    for i, edge in enumerate(slots):
        for y in edge:
            eligible[y].append(i)
    eligible[None] = [i for v in RIM for i in eligible[v]]
    order = [x for x, k in quota.items() for _ in range(k)]
    order += [None] * (len(slots) - len(order))
    rng = Random(seed)
    rng.shuffle(order)
    for row in eligible.values():
        rng.shuffle(row)
    owner = {}
    for y in order:
        todo = [y]
        came = {y: None}
        free = None
        for z in todo:
            for i in eligible[z]:
                if i not in owner:
                    free = i
                    break
                if owner[i] not in came:
                    came[owner[i]] = (z, i)
                    todo.append(owner[i])
            if free is not None:
                break
        assert free is not None
        while True:
            owner[free] = z
            if came[z] is None:
                break
            z, free = came[z]
    weight = Counter()
    for i, (x, y) in enumerate(slots):
        if owner[i] is None:
            owner[i] = next(v for v in (x, y) if v in RIM)
        if owner[i] == y:
            x, y = y, x
        assert owner[i] == x
        weight[x, y] += 1
    for v, k in quota.items():
        assert k == sum(t for (a, _), t in weight.items() if a == v)
    return weight, special


def jumps(faces, seed=0):
    """Convert an angular orientation to the two sets of jumps."""
    inc = graph(faces)
    T, virtual = stellate(faces)
    weight, special = angular(faces, seed)
    turn, step = Counter(), Counter()
    for a, b in inc:
        if a in RIM or (b, a) not in inc:
            continue
        e = pair(a, b)
        turn[a, b] = weight[a, e] if e in special else weight[a, b]
    for f in faces:
        S = sides(f)
        rim = any(e in sides(RIM) for e in S)
        if len(f) == 4:
            x = virtual[f]
            (missing,) = [v for v in f if weight[f, v]]
            extra = next(v for v in f if v != missing and v not in RIM)
            for v in f:
                turn[v, x] = 0 if v in RIM else weight[v, f]
                turn[x, v] = 1 + int(v == extra)
            ns = [e for e in S if e not in sides(RIM)]
            allowed = [v for v in f if (v not in RIM if rim else v != missing)]
            counts = Counter(allowed + [extra])
            selected = next(
                choice for choice in product(*ns) if Counter(choice) == counts
            )
            for a, b in S:
                if (a, b) in sides(RIM):
                    step[a, b], step[b, x], step[x, a] = 1, 2, 2
                else:
                    which = selected[ns.index((a, b))]
                    step[a, b] = 2
                    step[b, x] = 1 if which == b else 2
                    step[x, a] = 1 if which == a else 2
            continue
        normal = [e for e in S if pair(*e) not in special]
        reserved = [e for e in S if pair(*e) in special and weight[pair(*e), f]]
        groups = []
        for v in f:
            edges = [e for e in normal if v in e]
            groups.append(list(combinations(edges, weight[f, v])))
        for choice in product(*groups):
            suppressed = [e for row in choice for e in row]
            if rim or len(normal) == 1 or len(suppressed) == len(set(suppressed)):
                break
        else:
            raise AssertionError(f)
        for v, row in zip(f, choice):
            if v in RIM:
                continue
            for a, b in normal:
                if v in (a, b) and (a, b) not in row:
                    turn[v, b if a == v else a] += 1
        for e in S:
            if rim:
                step[e] = 1 if e in sides(RIM) else 2
            elif e in normal:
                step[e] = 1 + suppressed.count(e)
            else:
                step[e] = 1 if e in reserved else 2
    return validate(T, turn, step, virtual)


def validate(T, turn, step, virtual):
    I = graph(T)
    virtual = set(virtual.values())
    for v in {a for a, _ in I}:
        A = [turn[a, b] for a, b in I if a == v and (b, a) in I]
        if v in RIM:
            assert sum(A) == 0
        elif v in virtual:
            assert sorted(A) == [1, 1, 1, 2]
        else:
            assert sum(A) == 5 and max(A) == 1
    for f in T:
        assert sorted(step[e] for e in sides(f)) in ([1, 2, 2], [1, 1, 3])
    for e in I:
        a, b = e
        if e[::-1] in I:
            assert step[e] + step[b, a] + turn[e] + turn[b, a] == 5
            if step[e] == 3:
                assert not (set(I[e]) & (set(RIM) | virtual))
                assert set(I[b, a]) & virtual and step[b, a] == 2
            if turn[e] == 2:
                assert step[e] == step[b, a] == turn[b, a] == 1
        else:
            assert step[e] == 1
    return T, turn, step


def labels(T, turn, step):
    I = graph(T)
    edges = defaultdict(list)
    for (a, b), t in I.items():
        edges[t, a].append(((t, b), step[a, b]))
        if (b, a) in I:
            edges[I[b, a], a].append(((t, a), turn[a, b]))
    lab = {(t, v): v for t in T for v in t if v in RIM}
    todo = list(lab)
    for key in todo:
        for other, delta in edges[key]:
            expected = (lab[key] + delta) % 5
            if other not in lab:
                lab[other] = expected
                todo.append(other)
            assert lab[other] == expected
    assert len(lab) == len(T) * 3
    return lab


def shell(T, turn, step, lab, offset):
    """Reconstruct each fan solely from corners, check every old neighbor."""
    rim = RIM[offset:] + RIM[:offset]
    I = graph(T)
    A = defaultdict(set)
    own = defaultdict(list)
    deleted = {}
    for t in T:
        candidates = [
            (a, b) for a, b in sides(t) if (offset - lab[t, a]) % 5 < step[a, b]
        ]
        ((a, b),) = candidates
        (c,) = set(t) - {a, b}
        A[c].update((a, b))
        own[c].append((a, b))
    for (u, v), t in I.items():
        if (v, u) in I and (offset - lab[I[v, u], u]) % 5 < turn[u, v]:
            assert u not in deleted
            deleted[u] = v
    sites = {a for a, _ in I}
    assert set(deleted) == sites - set(RIM)
    assert set(A) == sites - set(rim[:2])
    assert set(deleted.values()) & set(RIM) == {rim[3]}
    erased = {pair(x, y) for x, y in deleted.items()}
    keep = {pair(*e) for e in I} - erased
    assert len(keep) == 2 * len(sites) - 3
    frontier = list(rim[:2])
    order = {}
    present = set(frontier)
    while len(present) < len(sites):
        v = min(x for x in sites - present if A[x] <= present)
        before = {x for a, x in I if a == v and x in present}
        before.update(x for x, a in I if a == v and x in present)
        assert before == A[v]
        j, k = (
            min(frontier.index(y) for y in before),
            max(frontier.index(y) for y in before),
        )
        seq = tuple(frontier[j : k + 1])
        assert before == set(seq)
        assert set(own[v]) == set(pairwise(seq))
        assert {x for x in before if pair(x, v) in keep} == {seq[0], seq[-1]}
        assert {x for x in deleted if deleted[x] == v} == set(seq[1:-1])
        order[v] = seq
        frontier[j + 1 : k] = [v]
        present.add(v)
    assert frontier == [rim[j] for j in (0, 4, 3, 2, 1)]
    return order, keep


def ico():
    return [
        f
        for i in RIM
        for f in (
            (i, (i + 1) % 5, 5 + i),
            (i, 5 + i, 5 + (i - 1) % 5),
            (5 + i, 5 + (i + 1) % 5, 10),
        )
    ]


def merge(faces, e):
    inc = graph(faces)
    x, y = e
    p, q = inc[x, y], inc[y, x]
    assert len(p) == len(q) == 3
    (a,) = set(p) - set(e)
    (b,) = set(q) - set(e)
    return [f for f in faces if f not in (p, q)] + [(y, a, x, b)]


def tower(m):
    faces = [
        (k + i, k + (i + 1) % 5, 5 + k + (i + 1) % 5, 5 + k + i)
        for k in range(0, 5 * m, 5)
        for i in RIM
    ]
    k = 5 * m
    faces += [(k + i, k + (i + 1) % 5, k + 5) for i in RIM]
    return merge(faces, (k + 1, k + 5))


def check(faces, seed=0):
    core(faces)
    T, turn, step = jumps(faces, seed)
    lab = labels(T, turn, step)
    for i in RIM:
        shell(T, turn, step, lab, i)
    return step


def certificate(faces, codes, overrides):
    """Replay fixed jumps to keep the printed examples independent of tie breaks."""
    T, virtual = stellate(faces)
    assert len(T) == len(codes)
    step = {e: int(c) for t, code in zip(T, codes) for e, c in zip(sides(t), code)}
    turn = {e: int(e[0] not in RIM) for e in graph(T)}
    assert overrides.keys() <= turn.keys()
    turn.update(overrides)
    return validate(T, turn, step, virtual)


def main():
    T, turn, step = certificate(ico(), ["122", "212", "212"] * 5, {})
    lab = labels(T, turn, step)
    for i in RIM:
        shell(T, turn, step, lab, i)
    order, keep = shell(T, turn, step, lab, 0)
    assert list(order.items()) == [
        (5, (0, 1)),
        (6, (5, 1)),
        (2, (6, 1)),
        (9, (0, 5)),
        (4, (0, 9)),
        (10, (9, 5, 6)),
        (7, (10, 6, 2)),
        (8, (4, 9, 10, 7)),
        (3, (4, 8, 7, 2)),
    ]
    print("Icosahedral disk:", len(keep), "retained edges")
    G = ico()
    for e in ((1, 5), (2, 6), (3, 8)):
        G = merge(G, e)
    T, turn, step = certificate(
        G,
        [
            "212",
            "122",
            "311",
            "122",
            "212",
            "212",
            "122",
            "212",
            "212",
            "221",
            "122",
            "212",
            "212",
            "221",
            "122",
            "212",
            "212",
            "221",
            "221",
            "122",
            "212",
        ],
        {(6, 7): 0, (7, 8): 0, (11, 5): 2, (12, 6): 2, (7, 6): 0, (13, 8): 2},
    )
    lab = labels(T, turn, step)
    for i in RIM:
        shell(T, turn, step, lab, i)
    for t, target in [((6, 7, 10), (0, 3, 4)), ((7, 6, 12), (3, 0, 1))]:
        assert tuple(lab[t, v] for v in t) == target
    print(
        "Exceptional triangle:",
        (6, 7, 10),
        "jumps",
        tuple(step[e] for e in sides((6, 7, 10))),
    )
    maps = [ico(), G, tower(1), tower(2), tower(4)]
    I = graph(ico())
    maps += [merge(ico(), e) for e in I if e[::-1] in I and e[0] < e[1]]
    for M in maps:
        for seed in (0, 1):
            check(M, seed)
    print(len(maps), "disk inputs, 2 runs each,", 10 * len(maps), "fan orders checked")


if __name__ == "__main__":
    main()
