"""Checks of deferred marker verification and adaptive membership access."""
from itertools import combinations, product

from graph import check, conjunction, pin_test, replace, size


def screening():
    # Cross two comparison clusters with two different marker blocks.
    rows = range(4)
    blocks = ((0, 2), (1, 3))
    nonempty = [set(i for i in rows if n >> i & 1) for n in range(1, 16)]
    total = retained = hidden = at_risk = simultaneous = 0
    for winners in product((0, 1), (2, 3)):
        pairs = [(j, j ^ 1) for j in winners]
        for pointers in product(range(5), repeat=4):  # 4 is invalid
            events = []
            for incident in nonempty:
                if any(k in incident and j not in incident for j, k in pairs):
                    continue
                o = pointers[min(incident)]
                if o in incident and all(pointers[j] == o for j in incident):
                    events.append((incident, o))
            for cover in nonempty:
                shown = {pointers[j if j in cover else k] for j, k in pairs
                         if j in cover or k in cover} - {4}
                paid = [(inc, o) for inc, o in events if cover & inc]
                check(all(o in shown for _, o in paid), "lost register")
                for marked in range(16):
                    pre, post = set(), set()
                    for block in blocks:
                        seen = [o for o in block if marked >> o & 1]
                        candidates = [o for o in seen if o in shown]
                        if len(candidates) == 1:
                            pre.add(candidates[0])
                            if len(seen) == 1:
                                post.add(candidates[0])
                    check(len(pre) <= len(blocks), "marker budget")
                    check(post == {o for o in shown if marked >> o & 1 and
                                   not marked >> (o ^ 2) & 1}, "deferred uniqueness")
                    selected = [inc for inc, o in paid if marked >> o & 1
                                and not marked >> (o ^ 2) & 1]
                    for inc in selected:
                        check(pointers[min(inc)] in post, "lost selected owner")
                    retained += len(selected)
                    hidden += len(pre - post)
                    at_risk += sum(o in pre - post for _, o in paid)
                    simultaneous += any(a.isdisjoint(b) for a, b in combinations(selected, 2))
                    total += 1
    check(total == 600000 and retained and hidden and simultaneous, "screening coverage")
    return dict(cases=total, true_selected=retained, hidden_rivals=hidden,
                covered_events_at_risk=at_risk,
                simultaneous_disjoint=simultaneous)


# Each row is a symbol giving a complete assignment for a two-row graph.
# The test forbidding i is incident to every row except i. Owner 0 has
# three elements and owner 1 has one. The other two rows own nothing.
ROWS = range(4)
OWNER = (1, 0, 0, 0)
PAIRS = list(combinations(ROWS, 2))
# 0..3 point to the owner, 4..9 are comparisons. The two owners have
# markers 10..11 and private choices 12..13. Signals 14..15 and names
# 16..19 are a two-bucket specialization. Unused coordinates are free.
SIGN, D, SUPPORT = 20, 14, 43
N = 1 << D
LIVE = 1 << SUPPORT


def template(i, bucket):
    o = OWNER[i]
    pins = {r: o for r in ROWS if r != i}
    for j, (u, v) in enumerate(PAIRS, 4):
        if i in (u, v):
            # Crossing comparison wins for the endpoint distinct from i.
            pins[j] = int(i == u)
    pins[10+o], pins[11-o] = 1, 0
    pins[12+o] = bucket
    pins[14+bucket], pins[15-bucket] = 1, 0
    pins[16+2*bucket] = i & 1
    pins[17+2*bucket] = i >> 1
    return pins


TERMS = [(i, b, template(i, b)) for i, b in product(ROWS, range(2))]


def good_input(pins):
    return sum(bit << j for j, bit in pins.items())


def locate(x):
    """All logic here is independent of the graph and of the learner."""
    if x >> 14 & 3 not in (1, 2):
        return None
    b = x >> 15 & 1
    i = x >> (16+2*b) & 3
    o = OWNER[i]
    if (x >> 10 & 3) != 1 << o or x >> (12+o) & 1 != b:
        return None
    if any(x >> j & 1 != o for j in ROWS if i != j):
        return None
    for j, pair in enumerate(PAIRS, 4):
        if i in pair and pair[x >> j & 1] == i:
            return None
    return i


def oracle(G, x):
    check(0 <= x < 1 << N, "query range")
    i = locate(x)
    return (x >> SIGN & 1) ^ int(i is not None and not (G >> i & 1))


def exact(G, row):
    """Return an ordinary tree given one YES row. No advice goes to the learner."""
    check(G >> row & 1, "missing witness")
    def owner_path(o):
        def chosen(b):
            def item(i):
                if G >> i & 1 or OWNER[i] != o:
                    return 0
                # The deferred marker test and the rest of the primary event.
                inside = [(11-o, 0)] + [(j, v) for j, v in template(i, b).items()
                                            if j < 10 and j != row]
                return conjunction(inside)
            j = 16+2*b
            lookup = (j, (j+1, item(0), item(2)), (j+1, item(1), item(3)))
            return conjunction([(14+b, 1), (15-b, 0)], lookup)
        return pin_test(10+o, 1, (12+o, chosen(0), chosen(1)))
    raw = (row, owner_path(0), owner_path(1))
    return SIGN, raw, replace(raw, lambda b: 1-b)


def reached(t, pins):
    if type(t) is int:
        yield pins, t
        return
    j, left, right = t
    if j in pins:
        yield from reached(t[1+pins[j]], pins)
    else:
        for b, child in enumerate((left, right)):
            yield from reached(child, {**pins, j: b})


def intersections(a, b):
    if any(j in a and a[j] != bit for j, bit in b.items()):
        return 0
    return LIVE >> len(a.keys() | b.keys())


def error(G, tree):
    """Exact cube counts by disjoint cylinders. Pad N-43 variables uniformly."""
    wrong = total = 0
    # All explicit occurrences are checked again on the archived
    # witness. Reuse identical suffixes here once the raw pins are set.
    def visit(t, pins):
        nonlocal wrong, total
        if type(t) is not int and t[0] <= SIGN:
            j, l, r = t
            check(j not in pins, "repeated raw test")
            visit(l, {**pins, j: 0})
            visit(r, {**pins, j: 1})
            return
        mass = LIVE >> len(pins)
        flips = sum(intersections(pins, p) for i, _, p in TERMS if not G >> i & 1)
        check(flips <= mass and SIGN in pins, "leaf")
        # The suffix tests independent padding bits in increasing order.
        # Count its output ones by splitting evenly at every question.
        pos = suffix(t, SIGN)
        wrong += (flips*(1-pos) + (mass-flips)*pos if not pins[SIGN] else
                  (mass-flips)*(1-pos) + flips*pos)
        total += mass
    from fractions import Fraction
    cache = {}
    def suffix(t, prev):
        if type(t) is int:
            return Fraction(t)
        j, l, r = t
        check(prev < j < SUPPORT, "independent suffix")
        if id(t) not in cache:
            cache[id(t)] = (suffix(l, j)+suffix(r, j))/2
        return cache[id(t)]
    visit(tree, {})
    check(total == LIVE, "leaf partition")
    return wrong


def learner(mq):
    """A finite learner for this family, accessing only the oracle."""
    left = [0, 1, 2, 3]
    found = 0
    last = 0
    while left:
        i = left.pop(-1 if last else 0)
        x = good_input(template(i, last)) | (last << SIGN)
        y = mq(x)
        check(mq(x) == y, "repeat consistency")
        last = y ^ (x >> SIGN & 1)
        if not last:
            found |= 1 << i
    if not found:
        return None
    row = min(i for i in ROWS if found >> i & 1)
    good = exact(found, row)
    # Flip on the first 13 padding bits being zero AND odd parity on
    # nine more fresh bits. Every leaf remains reachable after expansion.
    def parity(j, y):
        if j == SUPPORT:
            return y
        return j, parity(j+1, y), parity(j+1, 1-y)
    tails = [conjunction([(j, 0) for j in range(SIGN+1, SIGN+D)],
                         parity(SIGN+D, y), y) for y in (0, 1)]
    return replace(good, lambda y: tails[y])


def decode(G, t):
    """Test charged rows on reachable zero transcripts of the signed tree."""
    if t is None:
        return None
    for pins, label in reached(t, {SIGN: 0}):
        if label or len(pins)-1 > 36:
            continue
        charged = {j for j in ROWS if j in pins}
        charged.update(pair[1-pins[j]] for j, pair in enumerate(PAIRS, 4) if j in pins)
        charged.update(j % 2 for j in range(10, 14) if j in pins)
        if any(not (charged - {i}) for i in ROWS if not G >> i & 1):
            continue
        for i in sorted(charged):
            if G >> i & 1:
                return i
    return None


def trial():
    check(all(len(p) == 13 for _, _, p in TERMS), "term width")
    for (_, _, a), (_, _, b) in combinations(TERMS, 2):
        check(intersections(a, b) == 0, "disjointness")
    # Enumerate all points of all eight cylinders, both sign values.
    points = 0
    for i, _, p in TERMS:
        free = [j for j in range(SIGN+1) if j not in p]
        for pick in range(1 << len(free)):
            x = good_input(p) | sum((pick >> j & 1) << k for j, k in enumerate(free))
            check(locate(x) == i, "membership selector")
            points += 1
    check(sum(locate(x) is not None for x in range(1 << SIGN)) * 2 == points,
          "no extra activations")
    exacts = returned = 0
    depths, sizes = set(), set()
    paths = set()
    for G in range(16):
        for i in ROWS:
            if G >> i & 1:
                t = exact(G, i)
                leaves, depth = size(t)
                check(depth <= D and leaves <= N and error(G, t) == 0, "YES promise")
                exacts += 1
                depths.add(depth)
        calls = []
        def query(x):
            calls.append(x)
            return oracle(G, x)
        h = learner(query)
        check(len(calls) == 8 and calls[::2] == calls[1::2], "dialogue")
        paths.add(tuple(calls))
        solution = decode(G, h)
        if G == 0:
            check(h is None and solution is None, "NO output")
            continue
        leaves, _ = size(h)
        sizes.add(leaves)
        check(leaves > N and error(G, h)*N == LIVE, "weak tree at equality")
        check(solution is not None and G >> solution & 1, "missed YES graph")
        if G == 4:
            check(decode(0, h) is None, "unverified acceptance")
        returned += 1
    check(len(paths) > 1, "adaptivity control")
    return dict(n=N, s=N, term_count=len(TERMS), term_width=13, active_signed_prefixes=points,
                counted_dimension=SUPPORT, exact_trees=exacts, depth=sorted(depths),
                query_sequences=len(paths), queries_per_graph=8, returned=returned,
                error_numerator=LIVE//N, denominator=LIVE, weak_sizes=sorted(sizes))


def verify():
    return dict(screen=screening(), adaptive=trial())


if __name__ == "__main__":
    print(verify())
