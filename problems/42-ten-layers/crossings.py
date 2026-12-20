"""Exact crossing search for given halves and first pairing.

An optional witness is printed in ordinary order. The two files are in
signed coordinates. The first pairing gives the upper partners, one-based,
in order of the lower inputs. The enumeration has no comparator limit.
"""
import argparse
from itertools import combinations, permutations
from pathlib import Path

from check import parse_rows, check
from controls import run
from projections import apply, errors, free, masks, read, require, sorts
from pulses import bits, fields, graph, level_cost, signed


def physical(m, lower, upper, pairing, selected):
    first = [(i, 2*m-1-j) for i, j in enumerate(pairing)]
    layers = [first] + [list(a)+[(2*m-1-j, 2*m-1-i) for i, j in b]
                        for a, b in zip(lower, upper, strict=True)]
    for t, i, j in selected:
        layers[t+1].append((i, 2*m-1-j))
    return [sorted(row) for row in layers]


def compatible(x, selected):
    t, i, j = x
    return all(t != u or (i != a and j != b) for u, a, b in selected)


def covers(free_edges, lists, selected=(), compatible_edge=compatible):
    """Enumerate matchings hitting all lists, including nonminimal choices."""
    if not free_edges:
        if not lists:
            yield selected
        return
    if lists:
        option = min(lists, key=len) & free_edges
        if not option:
            return
        edge = min(option)
    else:
        edge = min(free_edges)
    rest = free_edges - {edge}
    # Even once all lists have been met, keep both branches.
    yield from covers(rest, lists, selected, compatible_edge)
    keep = {x for x in rest if compatible_edge(x, [edge])}
    yield from covers(keep, [v for v in lists if edge not in v],
                      selected+(edge,), compatible_edge)


def tests(m, pairing):
    groups = [[] for _ in range(m+1)]
    for x in range(1, 1 << m):
        available = (1 << m)-1-sum(1 << pairing[i] for i in bits(x))
        y = available
        while y:
            groups[x.bit_count()+y.bit_count()].append((x, y))
            y = (y-1) & available
    return groups


def requirements(m, lower, upper, previous, options, words):
    """List the first possible new cancellations for each unsorted word."""
    old = [[] for _ in lower]
    for t, i, j in previous:
        old[t].append((i, j))
    lists, active = set(), set()
    for x, y in words:
        choices = set()
        for t, (a, b) in enumerate(zip(lower, upper, strict=True)):
            x, y = run(a, x), run(b, y)
            for i, j in old[t]:
                if x >> i & 1 and y >> j & 1:
                    x ^= 1 << i
                    y ^= 1 << j
            for i in bits(x):
                for j in bits(y):
                    if (t, i, j) in options:
                        choices.add((t, i, j))
        active.update(choices)
        if (x and y) or (x | y) != (1 << m)-(1 << (m-(x | y).bit_count())):
            if not choices:
                return [frozenset()], active
            lists.add(frozenset(choices))
    return lists, active


def choices(m, lower, upper):
    return {(t, i, j) for t, (a, b) in enumerate(zip(lower, upper, strict=True))
            for i in free(a, m) for j in free(b, m)}


def complete(m, lower, upper, pairing, use_graph=True, dynamic=True):
    require(len(pairing) == m and sorted(pairing) == list(range(m)), "invalid pairing")
    require(len(lower) == len(upper) and sorts(m, lower) and sorts(m, upper),
            "need two half sorters at the same depth")
    if use_graph:
        edges = graph(m, lower, upper)
        if any(not (edges[i] >> j & 1) for i, j in enumerate(pairing)):
            return
    groups = tests(m, pairing)

    def advance(w, chosen, remaining):
        if w > m:
            # None of these positions can cancel on any test. Keep them
            # in the enumeration so it counts redundant gates too.
            for extra in covers(remaining, []):
                yield frozenset(chosen+extra)
            return
        lists, active = requirements(m, lower, upper, chosen, remaining, groups[w])
        for extra in covers(active, lists):
            future = {x for x in remaining-active if compatible(x, extra)}
            yield from advance(w+1, chosen+extra, future)

    if dynamic:
        yield from advance(2, (), choices(m, lower, upper))
        return

    a, b = level_cost(m, lower), level_cost(m, upper)
    levels = [[] for _ in range(2*m+1)]
    for t, i, j in choices(m, lower, upper):
        levels[a[t][i]+b[t][j]].append((t, i, j))

    def extend(w, chosen):
        if w > 2*m:
            yield frozenset(chosen)
            return
        options = {x for x in levels[w] if compatible(x, chosen)}
        lists = (requirements(m, lower, upper, chosen, options, groups[w])[0]
                 if w <= m else [])
        for extra in covers(options, lists):
            yield from extend(w+1, chosen+extra)

    yield from extend(2, ())


def direct_sets(pool, compatible_edge=compatible):
    if not pool:
        yield frozenset()
        return
    x = pool[0]
    for rest in direct_sets(pool[1:], compatible_edge):
        yield rest
        if compatible_edge(x, rest):
            yield rest | {x}


def idle_options(m, lower, upper):
    """Ordinary wire indices. All crossings and all internally inactive gates."""
    n = 2*m
    pool = {(t, i, n-1-j) for t, i, j in choices(m, lower, upper)}
    for flip, side in enumerate((lower, upper)):
        state = masks(m)
        for t, row in enumerate(side):
            for i, j in combinations(free(row, m), 2):
                if not state[i] & ~state[j]:
                    pool.add((t, n-1-j, n-1-i) if flip else (t, i, j))
            state = apply((row,), state)
    return pool


def ordinary(base, extra):
    layers = [row[:] for row in base]
    for t, i, j in extra:
        layers[t+1].append((i, j))
    return [sorted(row) for row in layers]


def fits(edge, prior):
    t, i, j = edge
    return all(t != u or (i not in (a, b) and j not in (a, b)) for u, a, b in prior)


def column_words(m, words):
    """One bit per signed test, with the upper side complemented and reversed."""
    return [sum(1 << k for k, (x, y) in enumerate(words)
                if (x >> i & 1 if i < m else not y >> (2*m-1-i) & 1))
            for i in range(2*m)]


def extend_idle(m, lower, upper, pairing):
    """All legal extensions, even those using extra internal gates.

    The one-token graph for the two supplied halves cannot be used here,
    since an extra internal gate may act in a mixed test after a deletion.
    """
    require(len(pairing) == m and sorted(pairing) == list(range(m)), "invalid pairing")
    require(len(lower) == len(upper) and sorts(m, lower) and sorts(m, upper),
            "need two half sorters at the same depth")
    base = physical(m, lower, upper, pairing, ())
    groups = [column_words(m, w) for w in tests(m, pairing)]

    def visit(w, selected, available):
        if w > m:
            for more in covers(available, [], compatible_edge=fits):
                yield frozenset(selected+more)
            return
        circuit = ordinary(base, selected)
        state = groups[w]
        active = {}
        for t, row in enumerate(circuit[1:]):
            state = apply((row,), state)
            for edge in available:
                u, i, j = edge
                if u == t:
                    hit = state[i] & ~state[j]
                    if hit:
                        active[edge] = hit
        failed = errors(state)
        needs = set()
        while failed:
            bit = failed & -failed
            options = frozenset(e for e, hit in active.items() if bit & hit)
            if not options:
                return
            needs.add(options)
            failed ^= bit
        for more in covers(set(active), needs, compatible_edge=fits):
            future = {z for z in available if z not in active and fits(z, more)}
            yield from visit(w+1, selected+more, future)

    yield from visit(2, (), idle_options(m, lower, upper))


def check_idle():
    """Small full-cube controls, with no reliance on the order of test weights."""
    tried = total = added = 0
    for m in (2, 3, 4):
        if m < 4:
            levels = fields(m, read(2*m))
            a, b, _ = zip(*levels[1:])
        else:
            a = [[(1, 3)], [(0, 1), (2, 3)], [(0, 2)], [(1, 2)], [(2, 3)]]
            b = [[(1, 3)], [(0, 3), (1, 2)], [(0, 1)], [(1, 2)], [(2, 3)]]
        options = sorted(idle_options(m, a, b))
        for pairing in permutations(range(m)):
            base = physical(m, a, b, pairing, ())
            expected = set()
            for subset in direct_sets(options, fits):
                tried += 1
                if sorts(2*m, ordinary(base, subset)):
                    expected.add(subset)
                    added += any(i >= m or j < m for t, i, j in subset)
            result = list(extend_idle(m, a, b, pairing))
            require(len(result) == len(expected) and set(result) == expected,
                    "different completions allowing extra internal gates")
            total += len(result)
    require((tried, total, added) == (119732, 196, 48), "internal gate controls changed")
    print("Allowing extra internal gates, totals", tried, total, added, flush=True)


def audit():
    check_idle()
    tried = successes = impossible = 0
    for m in (2, 3, 4):
        if m < 4:
            rows = fields(m, read(2*m))
            lower, upper, _ = zip(*rows[1:])
        else:
            # A small example with different half circuits.
            lower = [[(1, 3)], [(0, 1), (2, 3)], [(0, 2)], [(1, 2)], [(2, 3)]]
            upper = [[(1, 3)], [(0, 3), (1, 2)], [(0, 1)], [(1, 2)], [(2, 3)]]
        for a, b in ((lower, upper), (lower, upper[::-1])):
            if not sorts(m, b):
                continue
            for pairing in permutations(range(m)):
                truth = set()
                for r in direct_sets(sorted(choices(m, a, b))):
                    tried += 1
                    if sorts(2*m, physical(m, a, b, pairing, r)):
                        truth.add(r)
                successes += len(truth)
                impossible += not truth
                for prune, dynamic in ((False, False), (False, True), (True, True)):
                    actual = list(complete(m, a, b, pairing, prune, dynamic))
                    require(len(actual) == len(truth) and set(actual) == truth,
                            "crossing enumeration differs")
    require((tried, successes, impossible) == (59656, 148, 24),
            "crossing controls changed")
    print("Crossing schedules, solutions, impossible pairings",
          tried, successes, impossible, flush=True)
    here = Path(__file__).resolve().parent / "networks"
    side = parse_rows((here / "half8.txt").read_text().splitlines(), 8, 8)
    pairing = (0, 3, 2, 1, 4, 6, 5, 7)
    witness = parse_rows((here / "cancel16.txt").read_text().splitlines(), 16, 9)
    require(sum(map(len, witness)) == 61 and sorts(16, witness), "sixteen-wire witness")
    parts = signed(8, witness)
    require(sorted(parts[0][2]) == list(enumerate(pairing)) and
            all(sorted(a) == sorted(b) == sorted(r) for (a, b, _), r in
                zip(parts[1:], side, strict=True)), "incorrect witness halves or pairing")
    selected = next(complete(8, side, side, pairing), None)
    require(selected is not None and sorts(16, physical(8, side, side, pairing, selected)),
            "failed to synthesize a signed sixteen-wire sorter")
    check(16, witness)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lower", type=Path)
    parser.add_argument("upper", type=Path)
    parser.add_argument("pairing", type=int, nargs="+")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--static", action="store_true", help="use only pure position costs")
    mode.add_argument("--internal", action="store_true",
                      help="admit extra gates which are inactive on a half alone")
    args = parser.parse_args()
    pairing = tuple(i-1 for i in args.pairing)
    m = len(pairing)
    require(2 <= m <= 9, "need 2 to 9 partners")
    sides = []
    for name in (args.lower, args.upper):
        lines = name.read_text().splitlines()
        sides.append(parse_rows(lines, m, len(lines)))
    if args.internal:
        result = next(extend_idle(m, *sides, pairing), None)
    else:
        result = next(complete(m, *sides, pairing, dynamic=not args.static), None)
    if result is None:
        print("No extension works for these halves, pairing and selected options.")
        return
    net = (ordinary(physical(m, *sides, pairing, ()), result) if args.internal
           else physical(m, *sides, pairing, result))
    check(2*m, net)
    for row in net:
        print(" ".join(f"{i+1},{j+1}" for i, j in row))


if __name__ == "__main__":
    main()
