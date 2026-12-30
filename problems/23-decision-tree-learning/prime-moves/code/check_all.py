"""Independent truth-table checks of the moves and the integer proof steps."""
from collections import Counter
from itertools import combinations, product

from moves import around, ballot, compile_tree, learn, menus, sweep
from primes import Cones, bits, recover, subsets
from trees import predict, verify


def functions(n):
    if not n:
        return [(0,), (1,)]
    child = functions(n-1)
    return [x+y for x in child for y in child if all(a <= b for a, b in zip(x, y))]


def cube(values):
    # Independent minimization by strict inclusion over all words.
    yes = [i for i, y in enumerate(values) if y]
    no = [i for i, y in enumerate(values) if not y]
    primes = {x for x in yes if all(z == x or z & x != z for z in yes)}
    zeros = {x for x in no if all(z == x or z & x != x for z in no)}
    return primes, zeros


def address(values, full, c):
    data = full ^ c
    live = {}
    for a in subsets(c):
        active = {i for i in bits(data) if any(
            values[a | x] != values[a | x | i] for x in subsets(data ^ i))}
        if active:
            live[a] = active
    return live


def related(live, a):
    if a not in live:
        return set()
    connected = set()
    for b in live:
        lo, hi = a & b, a | b
        interval = {t for t in live if t & lo == lo and t & hi == t}
        todo, seen = [a], {a}
        while todo:
            u = todo.pop()
            for v in interval - seen:
                if u & v in (u, v):
                    todo.append(v)
                    seen.add(v)
        if b in seen:
            connected.add(b)
    return connected


def room(live, c, b):
    return max((t.bit_count() for a in live for t in subsets(c ^ a)
                if all(a | x in live for x in subsets(t) if x.bit_count() <= b)), default=0)


def replay_votes(primes, routes, m, c, w, b, stats):
    k = c.bit_count()
    assert k > 0
    p = primes[0]
    votes = ballot(routes, p, 4 * k)
    assert sum(f for i, f in votes.items() if i & c) * 2 >= k * m ** (4*k)
    assert sum(votes.values()) <= b * 4 * k * m ** (4*k)
    stats["walks"] += 1
    if m ** (4*k) <= 10000:
        brute = Counter()
        for word in product(range(m), repeat=4*k):
            z = p
            for i in word:
                q = routes[z][i]
                brute.update(bits(q & ~z))
                z = q
        assert votes == brute
        stats["enumerated_walks"] += m ** (4*k)


def check_one(values, n, stats, work):
    oracle, full = values.__getitem__, (1 << n) - 1
    actual, zeros = cube(values)
    counts = Counter()
    cached = Cones(oracle, n, counts)
    primes = recover(cached, n, n, counts, direct=False)
    assert set(primes) == actual
    assert counts["queries"] <= (n+1)*(len(actual) + len(zeros))
    stats["tables"] += 1
    stats["sparse_queries"] += counts["queries"]

    pairs = []
    for p, q in combinations(primes, 2):
        path = sweep(primes, p, q)
        u, v = p & ~q, q & ~p
        pieces = {z & side for z in path for side in (u, v)} - {0}
        assert max(Counter(x.bit_count() for x in pieces).values()) <= 2
        pairs.append((p, q, pieces))
        stats["pairs"] += 1
        stats["interiors"] += len(path)-2

    relevant = {i for i in bits(full) if any(values[x] != values[x | i]
                                            for x in range(full+1))}
    for c in subsets(full):
        stats["placements"] += 1
        k, live = c.bit_count(), address(values, full, c)
        w = max(map(len, live.values()), default=0)
        links = {a: related(live, a) for a in live}
        W = max((len(set().union(*(live[t] for t in links[a]))) for a in live), default=0)
        for p, q, pieces in pairs:
            if all(2 * (z & c).bit_count() < z.bit_count() for z in pieces):
                assert p & ~c and q & ~c and q & c in links[p & c]
                stats["light"] += 1
            stats["pair_tests"] += 1
        if len(relevant) > 2 * W:
            for p in primes:
                ms = list(menus(primes, p, 2*W+1, Counter()))
                good = sum(any(2*(z & c).bit_count() >= z.bit_count() for z in menu)
                           for menu in ms)
                assert good > W
                stats["menu_tests"] += 1
        trials = {(W, 1, 0)}
        for b in (1, 2):
            L = room(live, c, b)
            trials.add((w, b, L))
            routes = {}
            for p in primes:
                move = around(primes, p, b)
                if p & ~c:
                    extra = c & ~(p | sum(move))
                    assert extra.bit_count() <= L
                    for x in subsets(extra):
                        if x.bit_count() <= b:
                            assert set(bits(p & ~c)) <= live[(p & c) | x]
                    stats["outside"] += 1
                fixed = sum(1 for q in move.values() if q & c == p & c)
                assert fixed <= w
                stats["local_walk"] += 1
                routes[p] = tuple(list(move.values())[:2*w+1])
            if primes and all(len(x) == 2*w+1 for x in routes.values()):
                replay_votes(primes, routes, 2*w+1, c, w, b, stats)
        for budget, b, L in sorted(trials):
            t = compile_tree(primes, k, w, b, L, budget, work)
            depth, leaves = verify(t, n, oracle)
            assert depth <= k+w and leaves <= 1 << (k+w)
            assert tuple(predict(t, x) for x in range(full+1)) == values
            stats["trees"] += 1
            stats["leaves"] += leaves
            stats["evaluations"] += full+1


def reject_and_recover():
    """A bad address guess must not create a false positive certificate."""
    actual = Counter()
    rejected = 0
    for n in range(1, 5):
        for v in functions(n):
            t = learn(v.__getitem__, n, 0, 0, counts=actual)
            if t is not None:
                assert len(set(v)) == 1
                verify(t, n, v.__getitem__)
            else:
                rejected += 1
    assert rejected == 189 and actual["rejected"] > 0
    return rejected


if __name__ == "__main__":
    stats, work = Counter(), Counter()
    for n in range(5):
        for values in functions(n):
            check_one(values, n, stats, work)
    assert stats["tables"] == 199 and stats["placements"] == 2880
    for label, entries in (("certificate", stats), ("search", work)):
        print(label, dict(sorted(entries.items())))
    print("off-promise rejections", reject_and_recover())
