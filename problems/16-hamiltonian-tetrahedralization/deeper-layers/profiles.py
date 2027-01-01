"""Simultaneous induction certificates for X and Y sectors, including arbitrary central wheels."""

from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations, product


def family(s):
    return frozenset(s.split())


def trace(out, assignments):
    graph = defaultdict(list)
    for labels, w in assignments:
        for k in range(0, len(w), 2):
            a, b = labels[int(w[k])], labels[int(w[k + 1])]
            graph[a].append(b)
            graph[b].append(a)
    if any(len(adj) != (1 if v in out else 2) for v, adj in graph.items()):
        return None
    word = ""
    todo = set(graph)
    for x in out:
        if x not in todo:
            continue
        todo.remove(x)
        y, z = x, graph[x][0]
        while z not in out:
            todo.remove(z)
            j, k = graph[z]
            y, z = z, (j if k == y else k)
        todo.remove(z)
        word += str(out.index(x)) + str(out.index(z))
    if todo:
        return None
    return word


@cache
def binary(out, left, a, right, b):
    return trace(out, ((left, a), (right, b)))


@cache
def glue(out, *pieces):
    if len(pieces) == 1:
        return frozenset(
            t
            for w in pieces[0][1]
            if (t := trace(out, ((pieces[0][0], w),))) is not None
        )
    if len(pieces) == 2:
        (left, A), (right, B) = pieces
        return frozenset(
            t for a in A for b in B if (t := binary(out, left, a, right, b)) is not None
        )
    # Work with the first two pieces and discard any closed component.
    (left, A), (right, B) = pieces[:2]
    shared = set(left) & set(right)
    border = "".join(v for v in left + right if v not in shared)
    assert len(border) <= 10
    first = glue(border, (left, A), (right, B))
    return glue(out, (border, first), *pieces[2:])


TRI = family("01 02 12")
ONE = family("02 03 12 13 0123")
FULL = family("01 02 03 12 13 23 0123 0213")
WIRE = frozenset(("", "01"))
ID = glue("ABCDEF", ("AD", WIRE), ("BE", WIRE), ("CF", WIRE))
J = glue("ABCDEF", ("AD", WIRE), ("BECF", ONE))
H = glue("ABCDEF", ("AD", WIRE), ("BECF", FULL))
P = (
    ID,
    glue("ABCDEF", ("ADBE", ONE), ("CF", WIRE)),
    glue("ABCDEF", ("ADBE", FULL), ("CF", WIRE)),
)
OMIT = {
    "T": family("14 1425"),
    "S": family("03 0325"),
    "C": family("25 0325"),
    "B": family("14 0314"),
}


YALL = family(
    "01 0123 0124 0134 02 0213 0214 0234 03 0324 04 0413 12 1234 13 1324 14 23 24 34"
)
Q = family("0123 0124 0134 02 0234 03 0324 04 12 1234 13 1324 14")
EMPTY = frozenset()
X = (family("01 23 0123") | {""}, ONE, FULL)
L = family("23 24 34 0123 0124 0134")
BASE = [(0, L, EMPTY, EMPTY), (1, Q, EMPTY, EMPTY)]
for missing in (
    "03 12",
    "04 12",
    "03 14",
    "04 23",
    "14 23",
    "01 23",
    "01 24",
    "01 34",
    "03 24",
    "12 34",
):
    BASE.append((2, YALL - family(missing), EMPTY, EMPTY))
for missing, left, right in (
    ("0213 04 14 23", 1, 1),
    ("04 13", 0, 1),
    ("02 14", 1, 0),
    ("02 34", 1, 0),
    ("13 24", 0, 1),
):
    BASE.append(
        (2, YALL - family(missing), YALL if left else EMPTY, YALL if right else EMPTY)
    )


@cache
def mirror(G):
    trans = str.maketrans("01234", "10324")

    def f(w):
        z = w.translate(trans)
        parts = ["".join(sorted(z[i : i + 2])) for i in range(0, len(z), 2)]
        return "".join(sorted(parts))

    return frozenset(map(f, G))


def acceptable(k, G, L=EMPTY, R=EMPTY):
    return any(a == k and t <= G and l <= L and r <= R for a, t, l, r in BASE)


def wheel(S, Y):
    return glue("ABCDH", ("AKJQ", S), ("KBQDW", Y), ("CJHW", FULL))


def triangle_case():
    assert len(BASE) == 17
    for i, j in product((1, 2), repeat=2):
        M = glue("ABCD", ("AUCV", X[i]), ("UBVD", X[j]))
        assert M <= FULL and (M == FULL or i == j == 1)
    for (_, Y, _, _), S, W in product(BASE, X, X):
        if Y == L and S == W == X[0]:
            continue
        z = glue("ABCDH", ("AtCv", S), ("twvuH", Y), ("wBuD", W))
        assert any(len(w) == 2 and w[0] in "01" and w[1] in "234" for w in z)
    for i, a in enumerate(X):
        for w, b, _, _ in BASE:
            if i + w == 0:
                continue
            out = glue("ABCD", ("AULV", a), ("UBVDR", b), ("LRC", TRI))
            assert X[min(2, i + w)] <= out
    count = 0
    for (i, a, l, r), m, (j, b, u, v) in product(BASE, range(3), BASE):
        if not i + m + j:
            continue
        S = X[m]
        M = glue("ABCDH", ("AUCVr", a), ("UuVv", S), ("uBvDs", b), ("rsH", TRI))
        if not i + j and m == 1:
            M |= glue("ABCDH", ("aDCH", FULL), ("ABa", TRI))
        if not m:
            if not i:
                M |= u
            if not j:
                M |= mirror(r)
        left = wheel(S, b) if not i else EMPTY
        right = wheel(S, mirror(a)) if not j else EMPTY
        assert acceptable(min(2, i + m + j), M, left, right), (i, m, j, M, left, right)
        count += 1
    print("Triangle productions", count, flush=True)


@cache
def entry(x, y):
    return trace("ABCDEF", (("ABCuvw", x), ("uvwDEF", y)))


@lru_cache(10240)
def mul(a, b):
    out = {entry(x, y) for x in a for y in b}
    out.discard(None)
    return frozenset(out)


@cache
def top(G):
    return glue("ABCDE", ("ACuBDv", G), ("uvE", TRI))


@cache
def cut(G):
    """Keep the unused bottom rail face of a Y slot when omitting its B."""
    return glue("ABCDEF", ("ADBEV", G))


Jtab = [glue("ABCDEF", ("ADBEX", g), ("XCF", TRI)) for w, g, l, r in BASE]
assert Jtab[0] == J
assert cut(L) == OMIT["B"]


@cache
def initial(b):
    return Jtab[b], ID if not b else EMPTY, BASE[b][0], 1


def append(s, z):
    Q0, last, width, n = s
    i, b = z
    V = mul(Q0, P[i])
    M = mul(V, Jtab[b])
    if not b and not i:
        M |= mul(last, H)
    return M, V if not b else EMPTY, min(width + i + BASE[b][0], 2), min(n + 1, 3)


def check_open(states):
    counts = Counter()
    for t, _, w, k in states:
        if k < 2:
            continue
        for i, j, triangle in product(range(3), range(3), range(2)):
            # At least four green sites in the sphere.
            # The weights are capped at two here. A sum below two
            # would be the actual number of green edges, hence impossible.
            if w + i + j + triangle < 2:
                continue
            M = mul(mul(P[i], t), P[j])
            cover = (
                glue("ABCDE", ("pABqCD", M), ("pqE", TRI))
                if triangle
                else glue("ABCD", ("pABpCD", M))
            )
            cap = [t for t in cover if len(t) == 2]
            assert cap
            counts[len(cap)] += 1
    assert sum(counts.values()) == 20374
    print("Open bands", sum(counts.values()), sorted(counts.items()), flush=True)


def protected_products():
    R = mul(P[1], J)
    powers = [ID]
    for i in range(6):
        powers.append(mul(powers[-1], R))
    assert list(map(len, powers)) == [8, 13, 20, 22, 22, 22, 22]
    assert powers[3] == powers[6]
    assert mul(J, J) <= H and mul(mul(J, J), J) <= H and mul(H, J) == H


def short_words(zlim=3, rlim=10):
    starts = [initial(b) for b in range(len(BASE))]
    states = list(dict.fromkeys(starts))
    index = {s: i for i, s in enumerate(states)}
    edges = []
    labels = list(product(range(3), range(len(BASE))))
    for i, s in enumerate(states):
        edges.append({})
        for z in labels:
            r = append(s, z)
            if r not in index:
                index[r] = len(states)
                states.append(r)
            edges[i][z] = index[r]

    def bad(s):
        t, _l, w, d = s
        return d == 3 and w and not acceptable(w, top(t))

    hits = {j for j, s in enumerate(states) if bad(s)}
    keep = hits.copy()
    while True:
        more = {
            j for j, row in enumerate(edges) if any(k in keep for k in row.values())
        }
        if more <= keep:
            break
        keep |= more
    check_open(states)
    assert (len(states), len(hits), len(keep)) == (1150, 54, 95)
    print(
        "States",
        len(states),
        "need strengthening",
        len(hits),
        "live",
        len(keep),
        flush=True,
    )
    # A zero column with a leaf has constant transfer at power three.
    # A single column with a leaf has period three from that power.
    for j in range(len(states)):
        for z, n in [((0, 0), 1), ((1, 0), 3)]:
            q = j
            for _ in range(3):
                q = edges[q][z]
            r = q
            for _ in range(n):
                r = edges[r][z]
            assert q == r

    def walk(i, word, z, r, hist):
        key = (i, z, r)
        assert key not in hist
        if i in hits:
            yield word, states[i]
        for t, j in edges[i].items():
            if j not in keep:
                continue
            a = z + 1 if t == (0, 0) else 0
            b = r + 1 if t == (1, 0) else 0
            if a <= zlim and b <= rlim + 2:
                yield from walk(j, word + [t], a, b, hist | {key})

    for b, s in enumerate(starts):
        if index[s] in keep:
            yield from walk(index[s], [(None, b)], 0, 0, set())


def four(word):
    (_, i), (a, j), (b, k) = word
    return glue(
        "ABCDE",
        ("AtCu0", BASE[i][1]),
        ("tvuw", X[a]),
        ("vxwy1", BASE[j][1]),
        ("xzyq", X[b]),
        ("zBqD2", BASE[k][1]),
        ("01E2", FULL),
    )


def omitted(word, protected):
    """Return each ordinary triangle whose omission gives the matching."""
    parts = []
    for j, (i, b) in enumerate(word):
        if j:
            parts.append(
                (
                    P[i],
                    [(("S", j), OMIT["S"]), (("T", j), OMIT["T"])]
                    if i == 1 and j not in protected
                    else [],
                )
            )
        choices = [(("B", j), cut(BASE[b][1]))]
        if not b:
            choices.append((("C", j), OMIT["C"]))
        parts.append((Jtab[b], [] if j in protected else choices))
    prefix = [ID]
    suffix = [ID]
    for t, _ in parts:
        prefix.append(mul(prefix[-1], t))
    for t, _ in reversed(parts):
        suffix.append(mul(t, suffix[-1]))
    marks = defaultdict(set)
    for j, (t, choices) in enumerate(parts):
        for name, h in choices:
            all_paths = top(mul(mul(prefix[j], h), suffix[-2 - j]))
            for w in all_paths:
                marks[w].add(name)
    for w in glue("ABCDE", ("ACuBDv", prefix[-1])):
        marks[w].add(("L", -1))
    return marks


def unroll(word, zlim=3, rlim=10):
    """Positions around which repetitions are represented by this word."""
    fixed = set()
    for label, bound in (((0, 0), zlim), ((1, 0), rlim)):
        for i in range(1, len(word) - bound + 1):
            if word[i - 1] != label and all(t == label for t in word[i : i + bound]):
                # Do not touch the final three copies of a repeatable run.
                j = i + bound
                assert bound >= 3
                fixed.update(range(j - 3, j))
    return fixed


def sector(word, protected):
    n = len(word)
    p, x = "p", "x"
    r = lambda j: "r" + str(j)
    g = lambda j: "g" + str(j)
    d = 0
    faces = {}
    unknown = set()

    def tri(symbol, j, *t):
        if j in protected:
            unknown.update(t)
        else:
            faces[symbol, j] = set(t)

    for j, (a, b) in enumerate(word):
        if a:
            if a == 1:
                tri("S", j, r(j), g(d), g(d + 1))
                tri("T", j, p, g(d), g(d + 1))
            else:
                unknown.update((r(j), p, g(d), g(d + a)))
            d += a
        tri("B", j, x, r(j), r(j + 1))
        if not b:
            tri("C", j, g(d), r(j), r(j + 1))
        else:
            h = BASE[b][0]
            unknown.update((p, g(d), g(d + h), r(j), r(j + 1)))
            d += h
    tri("L", -1, x, r(0), r(n))
    boundary = {p, r(0), r(n), g(0), g(d)}
    assert len(boundary) == 5
    incidences = Counter(i for f in faces.values() for i in f)
    # Only complete ordinary links are charged against a degree bound.
    exact = {i: deg for i, deg in incidences.items() if i not in boundary | unknown}
    assert min(exact.values(), default=4) >= 4
    edges = defaultdict(set)
    for name, f in faces.items():
        for u in f:
            edges[tuple(sorted(f - {u}))].add(name)
    return {e: t for e, t in edges.items() if len(t) == 2}, boundary, exact, unknown


def feasible(choices, edges, boundary, exact, unknown):
    outgoing = Counter()
    incoming = defaultdict(list)

    def can(e, u, v):
        if v in exact and outgoing[v] >= exact[v] - 3:
            return False
        have = incoming[u]
        if not have:
            return True
        if u in unknown and u not in boundary or exact.get(u) == 4:
            return len(have) < 4
        return len(have) == 1 and bool(edges[e] & edges[have[0]])

    def walk(todo, blocked):
        if not todo:
            return True
        best = None
        for e in todo:
            opts = [
                (u, v) for u, v in [e, e[::-1]] if u not in blocked and can(e, u, v)
            ]
            if not opts:
                return False
            if best is None or len(opts) < len(best[1]):
                best = (e, opts)
        e, opts = best
        for u, v in opts:
            incoming[u].append(e)
            outgoing[v] += 1
            yes = walk(todo - {e}, blocked)
            outgoing[v] -= 1
            incoming[u].pop()
            if yes:
                return True
        return False

    return any(walk(set(choices), set(B)) for B in combinations(sorted(boundary), 3))


def audit(word, state):
    p, _, w, _ = state
    initial = top(p)
    if len(word) == 3 and acceptable(w, initial | four(word)):
        return "four"
    protected = unroll(word)
    drop = omitted(word, protected)
    edges, bd, deg, unknown = sector(word, protected)
    candidates = {
        g: {e for e, ts in edges.items() if ts & drop[g]} for g in YALL - initial
    }
    fixed = initial | {
        g for g, V in candidates.items() if not feasible(V, edges, bd, deg, unknown)
    }
    if acceptable(w, fixed):
        return "ordinary"
    active = YALL - fixed
    # If the supremum of possible matching sets misses every sufficient
    # table, its complement contains a minimal witness to that failure.
    for size in range(1, len(active) + 1):
        for M in combinations(active, size):
            if acceptable(w, YALL - set(M)):
                continue
            if any(not acceptable(w, YALL - (set(M) - {g})) for g in M):
                continue
            jointly = set.union(*(candidates[g] for g in M))
            if feasible(jointly, edges, bd, deg, unknown):
                print("joint failure", len(word) - 1, sorted(active), M, flush=True)
                return "fail"
    return "joint"


def all_quadrangles():
    tested = 0
    for i, j, k in product(range(len(BASE)), repeat=3):
        for a, b in product(range(3), repeat=2):
            m = min(2, BASE[i][0] + BASE[j][0] + BASE[k][0] + a + b)
            if not m:
                continue
            assert acceptable(m, four([(None, i), (a, j), (b, k)]))
            tested += 1
    assert tested == 44216
    print("Arbitrary full quadrilateral chambers", tested, flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run Python without optimization.")
    protected_products()
    triangle_case()
    all_quadrangles()
    tally = Counter()
    failures = []
    for word, state in short_words():
        kind = audit(word, state)
        tally[kind] += 1
        if kind == "fail":
            failures.append(word)
    print(tally, flush=True)
    assert tally == {"four": 19, "ordinary": 266, "joint": 5}
    assert not failures, failures[:4]


if __name__ == "__main__":
    main()
