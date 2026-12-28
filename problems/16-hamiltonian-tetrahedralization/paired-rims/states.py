"""Five-contact calculation for One triangular annulus. Standard library only."""
from functools import cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("The verification needs assertions. Run without -O.")


def states(*names):
    return frozenset(names)


def canonical(pairs):
    """Sort within and between pairs. LXRV denotes paths LX and RV."""
    return "".join(sorted("".join(sorted(pair)) for pair in pairs))


A = states("LR", "LX", "RX", "LRUV", "LXUV", "RXUV")
B = states("LU", "LV", "RU", "RV", "LRUV")
F = states("LR", "LV", "RV")
E = states("LR", "LU", "RU")
Z = states("LR", "LX", "RX")   # Reserved A, no lower row
ROOT = ("ab", "ac", "bc")     # a, b towards children and c towards parent


def universe():
    """Choose two or four contacts in cyclic order, pairing without crossings."""
    order = "XLUVR"
    for pair in combinations(order, 2):
        yield canonical([pair])
    for a, b, c, d in combinations(order, 4):
        yield canonical([(a, b), (c, d)])
        yield canonical([(a, d), (b, c)])


ALL = states(*universe())
assert len(ALL) == 20


def glue(parts, links, outer=""):
    """Trace paired arcs. '1R2L' joins R of part 1 to L of part 2.
    '1LL' exposes L of part 1 as L. With no outside, test for one circuit.
    """
    mate = {}
    for index, word in enumerate(parts, 1):
        assert len(set(word)) == len(word) and not len(word) % 2
        for i in range(0, len(word), 2):
            u, v = (str(index) + c for c in word[i:i+2])
            mate[u], mate[v] = v, u
    via = {}
    for pair in links.split():
        x, y = pair[:2], pair[2:]
        assert x != y and x not in via and y not in via
        if (x in mate) != (y in mate):
            return None
        via[x], via[y] = y, x
    boundary = {t[:2]: t[2] for t in outer.split()}
    assert len(boundary) == len(set(boundary.values())) == len(outer.split())
    assert not via.keys() & boundary.keys()
    assert mate.keys() <= via.keys() | boundary.keys()
    used, paths = set(), []
    for u in boundary:
        if u not in mate or u in used:
            continue
        w = u
        while True:
            v = mate[w]
            assert w not in used and v not in used
            used.update((v, w))
            if v in boundary:
                paths.append((boundary[u], boundary[v]))
                break
            w = via[v]
    if outer:
        if len(used) != len(mate):
            return None  # A closed component inside the block
        answer = canonical(paths)
        assert answer in ALL
        return answer
    assert mate
    w = next(iter(mate))
    while w not in used:
        used.update((w, mate[w]))
        w = via[mate[w]]
    return len(used) == len(mate)


def serial(P, Q, keep=""):
    """Juxtapose columns or append a column to the side of a rooted block."""
    assert keep in ("", "1", "2")
    out = "1LL 2RR 1UU 2VV" + (" " + keep + "XX" if keep else "")
    return frozenset(v for p, q in product(P, Q)
                     if (v := glue((p, q), "1R2L 1V2U", out)))


B2 = serial(B, B)
B3 = serial(B2, B)
assert B2 == states("LR", "LRUV", "LU", "LURV", "RV", "UV")
assert B3 == B | {"LURV"} and serial(B3, B) == B2
assert serial(F, B) == F and serial(B, E) == E


def fork(P, Q, turns=ROOT):
    """Combine adjacent blocks by adding one root."""
    links = "1R2L 1V2U 1X3a 2X3b"
    out = "1LL 2RR 1UU 2VV 3cX"
    return frozenset(v for p, q, t in product(P, Q, turns)
                     if (v := glue((p, q, t), links, out)))


@cache
def singleton(p, q, gap, turns):
    return fork(serial(states(p), gap, "1"), states(q), turns)


@cache
def row(p, Q, gap, turns):
    return frozenset().union(*(singleton(p, q, gap, turns) for q in Q))


def join(P, Q, gap=B, turns=ROOT):
    return frozenset().union(*(row(p, Q, gap, turns) for p in P))


@cache
def accepted(gap=None, left=F, right=E, last=Z):
    """Return all states of D that close to one cycle. The stem joins D to Z."""
    if gap is None:  # F D E Z
        links = "1R2L 1V2U 2R3L 2V3U 2X4X 3R4L 4R1L"
        return frozenset(d for d in ALL if any(
            glue((f, d, e, z), links) for f, e, z in product(left, right, last)))
    # F D gap Z E. The bottom row goes directly from the gap to E.
    links = "1R2L 1V2U 2R3L 2V3U 2X4X 3R4L 3V5U 4R5L 5R1L"
    return frozenset(d for d in ALL if any(
        glue((f, d, g, z, e), links)
        for f, g, z, e in product(left, gap, last, right)))


def minimal(items):
    kept = []
    for s in sorted(set(items), key=len):
        if not any(t <= s for t in kept):
            kept.append(s)
    return frozenset(kept)


def saturate(seeds, rule):
    current = minimal(seeds)
    while True:
        nxt = minimal(current.union(rule(current)))
        if current == nxt:
            return current
        current = nxt


def contexts(H, ordinary):
    for p, q in product(H, ordinary):
        yield join(p, q)
        yield join(q, p)


def plain_families():
    P = [saturate([A], lambda H: (join(p, q) for p, q in product(H, H)))]
    for j in range(1, 7):
        seeds = set(P[j-1])
        for cost, gap in enumerate((B, B2)):
            for i in range(1-cost, j):
                seeds.update(join(p, q, gap) for p, q in product(P[i], P[j-cost-i]))
        P.append(saturate(seeds, lambda H: contexts(H, P[0])))
    return P


def marked_ladders():
    """Reduce the numbers before and after the marked column to 0, 1 or 2."""
    choices = []
    for before, after in product((None, B, B2), repeat=2):
        if (before == B) != (after == B):
            continue
        for u, v in ("LR", "UV"):
            for turn in (states("LRUV"), states(*(s for s in B if len(s) == 2 and u in s)),
                         states(*(s for s in B if len(s) == 2 and v in s))):
                part = serial(before, turn) if before else turn
                choices.append(serial(part, after) if after else part)
    assert len(choices) == 30
    return minimal(choices)


def turn_family(P0, ladders):
    seeds = [states(x, x+"UV") for x in Z]
    for p, q in product(P0, repeat=2):
        seeds.extend(join(p, q, B, (t,)) for t in ROOT)
        seeds.extend(join(p, q, gap) for gap in ladders)
    return saturate(seeds, lambda H: contexts(H, P0))


def marked_closures(ladders):
    for gap in (None, B):
        for f in F:
            yield accepted(gap, left=states(f))
        for e in E:
            yield accepted(gap, right=states(e))
        for z in Z:
            yield accepted(gap, last=states(z))
    for gap in ladders:
        yield accepted(gap)


def ear_seed(h, Q):
    """First join above the leftmost leaf. Count three of four square edges."""
    out = set()
    for a, b in product(A, B):
        if sum(("L" in a, "U" in a, "R" in a, b != "LRUV")) != 3:
            continue
        prefix = serial(states(a), states(b), "1")
        if h > 1:
            prefix = serial(prefix, B if h == 2 else B2, "1")
        out.update(fork(prefix, Q))
    return frozenset(out)


def ear_families(P):
    H = []
    for j in range(5):
        seeds = set(H[-1]) if j else set()
        for h in (1, 2, 3):
            cost = int(h == 2)
            if cost <= j:
                seeds.update(ear_seed(h, q) for q in P[j-cost])
        for cost, gap in enumerate((B, B2)):
            for i in range(j):
                seeds.update(join(p, q, gap) for p, q in product(H[i], P[j-cost-i]))
        H.append(saturate(seeds, lambda K: (join(p, q) for p, q in product(K, P[0]))))
    return H


def verify_families():
    plain = plain_families()
    ears = ear_families(plain)
    ladders = marked_ladders()
    assert ladders == frozenset([
        states("LRUV"), states("LU", "LV"), states("RU", "RV"),
        states("LU", "RU"), states("LV", "RV"),
        states("LURV", "LV"), states("LURV", "RU")])
    assert accepted() == states("LR", "LV", "LVRX", "LXRU", "LXUV", "RU", "RXUV", "UV")
    assert accepted(B) == states("LRUV", "LV", "LVRX", "LX", "LXRU", "LXRV",
                                 "RVUX", "RXUV", "UV", "UX")
    assert accepted(B2) == states("LR", "LRUV", "LVRX", "LX", "LXRV", "LXUV",
                                  "RU", "RVUX", "RXUV", "UX")
    marked = turn_family(plain[0], ladders)
    for name, family, sizes in [
            ("ordinary", plain, [10, 63, 138, 198, 228, 267, 246]),
            ("fan ear", ears, [25, 75, 138, 168, 165])]:
        assert list(map(len, family)) == sizes
        print(name, *sizes)
        for j, rowsets in enumerate(family):
            for p in rowsets:
                if j <= (5 if name == "ordinary" else 2):
                    assert p & accepted()
                assert p & accepted(B)
                if j + 1 < len(family):
                    assert p & accepted(B2)
    tests = list(marked_closures(ladders))
    assert len(marked) == 179 and len(tests) == 25
    assert all(p & accepted() and p & accepted(B) for p in marked)
    assert all(p & t for p, t in product(plain[0], tests))
    print("turns", len(ladders), "ladder sets,", len(marked), "block sets,",
          len(tests)*len(plain[0]), "marked closures")


def verify_size():
    """In increasing word length, join each pair of newly retained sets once."""
    retained = frozenset({A})
    fresh = [frozenset(), retained]
    for size in range(2, 53):
        seeds = set(retained)
        for h, gap in enumerate((B, B2), 1):
            for i in range(1, size-h):
                seeds.update(join(p, q, gap) for p, q in product(fresh[i], fresh[size-h-i]))
        nxt = minimal(seeds)
        fresh.append(nxt-retained)
        retained = nxt
        if size in (44, 51, 52):
            gap = {44: None, 51: B2, 52: B}[size]
            assert len(retained) == {44: 481, 51: 474, 52: 491}[size]
            assert all(p & accepted(gap) for p in retained)
            print("Length", size, "retained sets", len(retained), "all close")
