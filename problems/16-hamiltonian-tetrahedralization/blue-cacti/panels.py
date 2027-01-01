"""Two red runs of arbitrary length on a triangular blue block."""

from collections import Counter
from functools import cache, lru_cache

from profiles import (
    TRI,
    WIRE,
    I,
    bases,
    bits,
    concat,
    fuse,
    inverse_tests,
    mirror,
    six,
    table,
)
from wheels import data, shift


@cache
def singleton(w, x, y):
    """Glue the bottom star under two ordinary arm profiles."""
    out = fuse("ABCDEF", ("ABuikv", six[x]), ("ikwDEz", six[y]), ("CuvFzw", six[w]))
    return (1 << six.index(out)) if out else 0


@lru_cache(32768)
def close_under(w, m, n):
    out = 0
    for x in bits(m):
        for y in bits(n):
            out |= singleton(w, x, y)
    return out


@lru_cache(32768)
def join(lower, left, right):
    out = 0
    for w in bits(lower):
        out |= close_under(w, left, right)
    return out


@cache
def part(j, a, b):
    if j:
        return table("ABCDEF", ("BEu", a), ("CFu", b), ("AD", WIRE))
    return table("ABCDEF", ("ADu", a), ("BEu", b), ("CF", WIRE))


@cache
def bottom(a, b, c, d):
    return table("ABCDEF", ("ABx", a), ("CFy", b), ("EDz", c), ("xyz", d))


def panel(n, f, expression, secret=None):
    flags = [(f >> i) & 1 for i in range(3)]
    ts, labels, base, hidden = [], [], [], set()
    key = lambda u, v: tuple(sorted((u, v)))
    gi = ri = depth = 0

    def add(x, y, z, hide=False):
        t = len(ts)
        ts.append((x, y, z))
        labels.append((key(x, y), key(x, z), key(y, z)))
        if hide:
            hidden.add(t)
        return t

    def parse(u, expr):
        nonlocal ri, gi, depth
        leg = []
        for op in expr:
            r, g = "r" + str(ri), "g" + str(gi)
            if op == "h":
                gi += 1
                ri += 1
                rr, gg = "r" + str(ri), "g" + str(gi)
                add("p", g, gg, True)
                add(r, g, gg, True)
                add(gg, r, rr, True)
                add(u, r, rr, True)
                leg.append(("h", None, None))
            elif op in ("a", "A"):
                ri += 1
                rr = "r" + str(ri)
                leg.append(("a", add(g, r, rr, op == "A"), add(u, r, rr, op == "A")))
            elif op in ("p", "P"):
                gi += 1
                gg = "g" + str(gi)
                leg.append(("p", add("p", g, gg, op == "P"), add(r, g, gg, op == "P")))
            else:
                assert isinstance(op, tuple)
                depth += 1
                z = "z" + str(depth)
                a = add(r, u, z)
                sub = parse(z, op)
                b = add("r" + str(ri), u, z)
                leg.append((sub, a, b))
        return leg

    base.append(add("r0", "h", "x"))
    left = parse("x", ("p",) * flags[0] + tuple(pure(n)))
    base.append(add("r" + str(ri), "x", "y"))
    right = parse("y", ("p",) * flags[1] + tuple(expression) + ("p",) * flags[2])
    base.append(add("r" + str(ri), "y", "h"))
    t = add("h", "x", "y")
    base.append(t)
    labels[t] = (key("h", "x"), key("x", "y"), key("h", "y"))
    rim = ["p", "g0", "r0", "h", "r" + str(ri), "g" + str(gi)]
    ends, _ = data(ts, rim)
    ordinary = set(range(len(ts))) - hidden
    degeneracy = {v for i in hidden for v in ts[i]}
    neighbors = {i: set() for i in ordinary}
    for pair in ends.values():
        if len(pair) == 2 and all(i in ordinary for i in pair):
            a, b = pair
            neighbors[a].add(b)
            neighbors[b].add(a)

    def profile(omit=(), forced=()):
        opts = [("",) if i in omit else tuple(TRI) for i in range(len(ts))]
        for e in forced:
            for i in ends[e]:
                j = str(labels[i].index(e))
                opts[i] = tuple(x for x in opts[i] if j in x)
        lower = bottom(*(opts[i] for i in base))

        def chain(leg):
            out = I
            for kind, a, b in leg:
                if kind == "h":
                    mask = secret
                elif kind in ("a", "p"):
                    mask = part(kind == "a", opts[a], opts[b])
                else:
                    mask = attach(chain(kind), opts[a], opts[b])
                out = concat(out, mask)
            return out

        return join(lower, chain(left), chain(right))

    return ts, rim, ends, ordinary, degeneracy, neighbors, profile


def pure(n):
    return "a" + "".join("PA" if n >= 7 and 2 <= j <= 4 else "pa" for j in range(1, n))


@cache
def attach(m, a, b):
    return table(
        "ABCDEF", ("ABuDEv", tuple(six[i] for i in bits(m))), ("Cuw", a), ("Fvw", b)
    )


def orientation(ends, ordinary, incident, rim):
    relevant_edges = [
        (e, set(pair))
        for e, pair in ends.items()
        if len(pair) == 2 and set(pair) <= ordinary
    ]

    @cache
    def could(block):
        need = [(e, pair) for e, pair in relevant_edges if block & pair]
        recv, sent = {}, Counter()

        def recurse(edges):
            if not edges:
                return True
            best = None
            for i, ((a, b), pair) in enumerate(edges):
                possible = []
                for u, v in ((a, b), (b, a)):
                    if u in incident and sent[u] >= len(incident[u]) - 3:
                        continue
                    arrows = recv.get(v, [])
                    if len(arrows) >= 2 or arrows and not arrows[0] & pair:
                        continue
                    if (
                        v in rim
                        and not arrows
                        and sum(bool(recv.get(w)) for w in rim) >= 3
                    ):
                        continue
                    possible.append((u, v))
                if not possible:
                    return False
                if not best or len(possible) < len(best[0]):
                    best = possible, i, pair
            available, i, pair = best
            for u, v in available:
                sent[u] += 1
                recv.setdefault(v, []).append(pair)
                won = recurse(edges[:i] + edges[i + 1 :])
                recv[v].pop()
                sent[u] -= 1
                if won:
                    return True
            return False

        return recurse(need)

    return could


def outcomes(n, m, f, tests):
    """Maximal simultaneous failures for two pure arms, with one fixed geometry."""
    setup = panel(n, f, tuple(pure(m)))
    ts, rim, ends, ordinary, hidden_sites, neighbors, profile = setup
    raw = profile()
    unresolved = {1 << i for i in range(1, len(six)) if not raw >> i & 1}
    conflict = [0] * 51
    if n == m == 2 and not f & 2:
        unresolved -= {1 << i for i in bits(shift(f))}
    count = Counter()
    if not unresolved:
        return [0]
    incident = {
        v: {i for i in ordinary if v in ts[i]}
        for v in set(sum(ts, ())) - hidden_sites - set(rim)
    }
    for v, fan in incident.items():
        if len(fan) != 5:
            continue
        gaps = {}
        for i in fan:
            forced = [e for e, a in ends.items() if v in e and i not in a]
            assert len(forced) == 3
            gaps[i] = profile((i,), forced)
            for j in neighbors[i] & fan & gaps.keys():
                hits = {s for s in unresolved if s & gaps[i] and s & gaps[j]}
                for h in bits(gaps[j]):
                    conflict[h] |= gaps[i]
                for h in bits(gaps[i]):
                    conflict[h] |= gaps[j]
                unresolved -= hits
                count["pair"] += len(hits)
        if not unresolved:
            return [0]

    singles = {i: profile((i,)) for i in ordinary if neighbors[i]}
    could = orientation(ends, ordinary, incident, rim)
    for s in unresolved.copy():
        forced = frozenset(i for i, cover in singles.items() if s & cover)
        if not could(forced):
            count["one"] += 1
            unresolved.remove(s)

    if not unresolved:
        return [0]
    bitsLeft = list(bits(sum(unresolved)))
    pairs = [
        (i, j, profile((i, j)))
        for i in singles
        for j in singles
        if i < j and j not in neighbors[i]
    ]
    viable = []
    for i in bitsLeft:
        s = 1 << i
        required = [(a, b) for a, b, mask in pairs if s & mask]
        forced = frozenset(a for a, mask in singles.items() if s & mask)
        if could(forced):
            viable.append((s, conflict[i], forced, required))

    def satisfiable(used, needed):
        if not could(used):
            return False
        for i, j in needed:
            if i not in used and j not in used:
                return satisfiable(used | {i}, needed) or satisfiable(
                    used | {j}, needed
                )
        return True

    outputs = []

    def rec(left, miss, err, needs):
        if not left:
            if any(miss & m == miss for m in outputs):
                return
            assert all(t & ~miss for t in tests)
            outputs[:] = [m for m in outputs if m & miss != m]
            outputs.append(miss)
            return
        if any((miss | sum(t[0] for t in left)) & ~m == 0 for m in outputs):
            return
        (s, bad, forced, request), remain = left[0], left[1:]
        if satisfiable(err | forced, needs + request):
            rec(
                [z for z in remain if not z[0] & bad],
                miss | s,
                err | forced,
                needs + request,
            )
        rec(remain, miss, err, needs)

    rec(viable, 0, frozenset(), [])
    return outputs


def cover(n, f, expression, tests, secret=None, doubles=True):
    ts, rim, ends, ordinary, hidden_sites, neighbors, profile = panel(
        n, f, expression, secret
    )
    raw = profile()
    unresolved = {s for s in tests if not s & raw}
    count = Counter(ordinary=len(tests) - len(unresolved))
    if not unresolved:
        return count, []
    incident = {
        v: {i for i in ordinary if v in ts[i]}
        for v in set(sum(ts, ())) - hidden_sites - set(rim)
    }
    for v, fan in incident.items():
        if len(fan) != 5:
            continue
        gaps = {}
        for i in fan:
            forced = [e for e, a in ends.items() if v in e and i not in a]
            assert len(forced) == 3
            gaps[i] = profile((i,), forced)
            for j in neighbors[i] & fan & gaps.keys():
                hits = {s for s in unresolved if s & gaps[i] and s & gaps[j]}
                unresolved -= hits
                count["pair"] += len(hits)
        if not unresolved:
            return count, []

    singles = {i: profile((i,)) for i in ordinary if neighbors[i]}
    could = orientation(ends, ordinary, incident, rim)
    for s in unresolved.copy():
        forced = frozenset(i for i, cover in singles.items() if s & cover)
        if not could(forced):
            count["one"] += 1
            unresolved.remove(s)

    if doubles and unresolved:
        pairs = [
            (i, j, profile((i, j)))
            for i in singles
            for j in singles
            if i < j and j not in neighbors[i]
        ]
        for s in unresolved.copy():
            needed = [(i, j) for i, j, a in pairs if s & a]
            forced = frozenset(i for i, cov in singles.items() if s & cov)

            @cache
            def fail(used, needed=needed):
                if not could(used):
                    return False
                for i, j in needed:
                    if i not in used and j not in used:
                        return fail(used | {i}) or fail(used | {j})
                return True

            if not fail(forced):
                count["two"] += 1
                unresolved.remove(s)
    return count, [[six[i] for i in bits(s)] for s in sorted(unresolved)]


def all_pure():
    """Check every reduced pure pair against the supplied child basis."""
    tests = inverse_tests()[3]
    _, t = bases()
    panels = []
    for n in range(2, 10):
        for m in range(n, 10):
            for f in range(8):
                for miss in outcomes(n, m, f, tests):
                    for z in (miss, mirror(miss)):
                        # No listed request in the retained lower bound was lost.
                        assert any(not v & z for v in t)
                        if not any(b & z == z for b in panels):
                            panels = [b for b in panels if b & z != b] + [z]
    sizes = Counter(m.bit_count() for m in panels)
    print("Pure triangle pairs", len(panels), sizes, flush=True)
    assert sizes == {2: 32, 1: 7, 3: 2}
