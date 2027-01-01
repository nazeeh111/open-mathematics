"""Finite verification of the forest theorem. No input tables or external data."""

from collections import Counter, defaultdict
from functools import cache
from itertools import product

from disks import Patch
from tracks import (SIX, TRI, W, J, L, P, RICH, COLUMN, X, ID, close, bridge,
                    check_basic, pure, glue, multiply, minima, offer, pack, power,
                    unpack, subset)


def simultaneous(n):
    """Compute all maximal losses consistent with our necessary conditions."""
    patch = Patch((n,), "child")
    options = patch.alternatives(2)
    outcomes = {w: patch.hits(options[w]) for w in SIX[1:]}
    active = [w for w, hits in outcomes.items() if hits]
    start = frozenset()
    queue = [start]
    seen = {start}
    masks = set()
    for b in queue:
        missed = {w for w in active if all(b & choice for choice in options[w])}
        masks.add(pack(set(SIX[1:]) - missed))
        for w in active:
            if w in missed:
                continue
            for hit in outcomes[w]:
                total = b | hit
                if total not in seen:
                    seen.add(total)
                    if patch.possible(total):
                        queue.append(total)
    return minima(masks)


def pure_cases():
    profiles, lengths, strip_lengths, strips = {}, [], [], {}
    for n in range(3, 13):
        profiles[n] = simultaneous(n)
        lengths.append(len(profiles[n]))
        if n >= 4:
            root = Patch((n,))
            assert root.table() == close(pure(n))
            options = root.alternatives(2)
            for w in W:
                assert not root.hits(options[w]), (n, w)
        if n <= 11:
            patch = Patch((n,), "strip")
            assert patch.table() == unpack(pure(n))
            options = patch.alternatives(1)
            strips[n] = pack(w for w in SIX[1:] if not patch.hits(options[w]))
            strip_lengths.append(strips[n].bit_count())
    assert lengths == [24, 11, 8, 6, 2, 2, 2, 6, 4, 1], lengths
    assert strip_lengths == [21, 22, 28, 33, 34, 34, 31, 33, 34], strip_lengths
    print("Pure children", lengths)
    print("Pure roots full. Open strips", strip_lengths, flush=True)
    return profiles, strips


SIDES = [(0, 0)] + list(product(range(1, 6), range(2)))


@cache
def flank(side, left):
    n, flag = side
    if n == 0:
        assert flag == 0
        return ID
    a, b = pure(n), COLUMN[flag]
    return multiply(a, b) if left else multiply(b, a)


def surround(left, v, right):
    return multiply(multiply(flank(left, True), v), flank(right, False))


def contexts(profiles):
    initial = {m: n for n in (3, 4) for m in profiles[n]}
    assert len(initial) == 35
    queue = sorted(initial)
    seen = set(queue)
    back = defaultdict(list)
    roots = []
    for m in queue:
        for a, b in product(SIDES, repeat=2):
            count = a[0] + b[0]
            if not count:
                continue
            s = surround(a, m, b)
            if count >= 2 and close(s) != W:
                roots.append(((a, b), m, W - close(s)))
            t = bridge(s)
            back[t].append(((a, b), m))
            if t not in seen:
                seen.add(t)
                queue.append(t)
    live = {m for _, m, _ in roots}
    active = list(live)
    initial_live = len(active)
    for m in active:
        for _, prev in back[m]:
            if prev not in live:
                live.add(prev)
                active.append(prev)
    all_k, safe = minima(seen), minima(seen - live)
    stats = (len(seen), sum(map(len, back.values())), len(roots), initial_live,
             len(live), len(all_k), len(safe))
    print("Context graph", stats, flush=True)
    assert stats == (825, 99000, 540, 212, 266, 229, 203)
    assert min(m.bit_count() for m in all_k) == 40
    for n in range(5, 13):
        for m in profiles[n]:
            assert any(subset(s, m) for s in safe)
    return all_k, safe, roots, back, live, initial


def prefix_tables(all_k, safe, strips):
    """Saturate lower bounds, remembering weight, last tooth and branching."""
    letters = [(J, 1, True, 0), (RICH, 1, False, 2)]
    letters += [(m, 2, False, 1) for m in all_k]
    rows = defaultdict(list)
    queue = []

    def insert(m, state):
        if offer(rows[state], m):
            queue.append((m, state))

    def extensions(m, state):
        n, tooth, count = state
        for column in COLUMN:
            u = multiply(m, column)
            for t, cost, end, delta in letters:
                if column == ID and tooth and end:
                    continue
                yield multiply(u, t), (min(4, n + cost), end, min(2, count + delta))

    for m, n, tooth, count in letters:
        insert(m, (n, tooth, count))
    for m, state in queue:
        if m in rows[state]:
            for new, key in extensions(m, state):
                insert(new, key)

    # Check the final invariant directly, independently of queue order.
    checks = 0
    for state, row in rows.items():
        n, _, h = state
        for m in row:
            if n >= 3 and h:
                assert any(subset(x, bridge(m)) for x in all_k)
            if h == 2:
                if n >= 3:
                    assert any(subset(x, bridge(m)) for x in safe)
                if n == 4:
                    assert close(m) == W
            for z, key in extensions(m, state):
                assert any(subset(x, z) for x in rows[key])
                checks += 1
    for m, n, tooth, count in letters:
        assert any(subset(x, m) for x in rows[n, tooth, count])
    size = sum(map(len, rows.values()))
    assert size == 829
    print("Prefix invariant", size, "extensions", checks, "starts", len(letters))

    def lower_bounds(w):
        tables = [m for (n, _, h), row in rows.items() if n >= w and h for m in row]
        tables.extend(m for n, m in strips.items() if n >= w)
        return minima(tables)

    def frame(raw):
        return minima(multiply(multiply(a, m), b) for m in raw
                      for a, b in product(COLUMN, repeat=2))

    three, four = map(lower_bounds, (3, 4))
    framed_three, framed_four = map(frame, (three, four))
    sizes = tuple(map(len, (three, framed_three, four, framed_four)))
    assert sizes == (262, 289, 105, 142), sizes
    print("Exposed strips", sizes, flush=True)
    return three, framed_three, framed_four


def expand(context):
    def lengths(side):
        k, flag = side
        yield side
        if k >= 3:
            yield k + 3, flag
    return product(*(lengths(side) for side in context))


def repair(roots, back, live, initial):
    """Expose one predecessor at a time, rejecting any unresolved branch."""
    seen = defaultdict(set)
    levels = Counter()
    terminal = set()

    def visit(chain, m, requested):
        fresh = requested - seen[chain, m]
        if not fresh:
            return
        seen[chain, m].update(fresh)
        levels[len(chain)] += len(fresh)
        p = Patch(chain, hole=m)
        alts = p.alternatives(1, fresh)
        needed = {w for w in fresh if p.hits(alts[w])}
        if not needed:
            return
        if m is None:
            assert not p.protected and len(p.faces) <= 29
            alts = p.alternatives(2, needed)
            for w in needed:
                assert not p.hits(alts[w]), (chain, w)
                terminal.add((chain, w))
            return
        # Depth is a tested conclusion. Any unresolved branch fails the run.
        assert len(chain) < 5, (chain, needed)
        assert m in live and (m in initial or back[m])
        if m in initial:
            visit(chain + (initial[m],), None, needed)
        for context, prev in back[m]:
            assert prev in live
            for actual in expand(context):
                visit(chain + (actual,), prev, needed)

    for context, m, needed in roots:
        assert needed
        for actual in expand(context):
            visit((actual,), m, needed)
    assert len(terminal) == 24
    print("Reverse requests by depth", sorted(levels.items()))
    print("Terminal two-omission checks", len(terminal), flush=True)
    return terminal


def openings(three, framed_three, framed_four):
    """The five types of join remaining around a removed triangle."""
    from tracks import FULL

    for labels in ("ABxy", "xyAB"):
        assert glue("ABC", (labels, FULL), ("xyC", TRI)) == TRI
    for i, j in product(X, repeat=2):
        assert glue("ABC", ("uaAx", i), ("abxyC", W), ("buyB", j)) == TRI
    assert L <= W
    for i, j, k in product(X, repeat=3):
        assert glue("ABC", ("xyzwA", W), ("yuwh", i), ("uvhlB", L),
                    ("vrlf", j), ("rnfkC", L), ("nxkz", k)) == TRI
    for v in framed_four:
        assert glue("ABC", ("uvBxyC", unpack(v)), ("uxvyA", L)) == TRI
    # The two blue strips have over 75000 table combinations. Tabulate
    # the binary relation for each pair of single matchings first.
    for target in sorted(TRI):
        partners = {}
        for a in SIX:
            partners[a] = pack(b for b in SIX if target in glue(
                "ABC", ("xyAvzi", (a,)), ("vzjxyB", (b,)), ("ijC", TRI)))
        for u in three:
            mask = 0
            for a in unpack(u):
                mask |= partners[a]
            assert all(mask & v for v in framed_three)
    print("Openings with one or two blue sites", len(framed_four),
          len(three) * len(framed_three), flush=True)


def open_bands(all_k):
    """Optional variant with a red apex anywhere inside the leaf run."""
    front = [power(multiply(P, J), n) for n in range(6)]
    back = [power(multiply(J, P), n) for n in range(6)]

    @cache
    def count(table):
        paths = glue("ABCDE", ("pABqCD", unpack(table)), ("pqE", TRI))
        return sum(len(x) == 2 for x in paths)

    hist = Counter()
    for left, right in product(front, back):
        if left == right == ID:
            continue
        for i, j in product(COLUMN, repeat=2):
            a, b = multiply(left, i), multiply(j, right)
            for m in (*all_k, RICH):
                hist[count(multiply(multiply(a, m), b))] += 1
    assert hist == {7: 2, 8: 20, 9: 302, 10: 31876}
    assert all(count(multiply(a, P)) for a in front[1:])
    print("Red apex", sum(hist.values()) + 5, "tests")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_basic()
    profiles, strips = pure_cases()
    all_k, safe, roots, back, live, initial = contexts(profiles)
    import crosscheck
    crosscheck.check(SIX, sorted(W), RICH, all_k, safe)
    bounds = prefix_tables(all_k, safe, strips)
    repair(roots, back, live, initial)
    openings(*bounds)
    open_bands(all_k)


if __name__ == "__main__":
    main()
