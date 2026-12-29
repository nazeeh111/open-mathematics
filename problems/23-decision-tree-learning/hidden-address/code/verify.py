"""Recompute finite checks with Python 3.10+. No outside files or packages."""
from functools import lru_cache
from itertools import combinations
from math import comb
import json
from repair_learner import bits, subsets, repair_pools, learn, evaluate, minimize
from example import example


def live_key(ask, c, data):
    vals = tuple(bool(ask(c | z)) for z in subsets(data))
    return vals if min(vals) != max(vals) else None


def support_size(ask, c, data):
    return sum(any(ask(c | x) != ask(c | x | i) for x in subsets(data ^ i))
               for i in bits(data))


def check_tree(tree, ask, free, ones=0):
    if type(tree) is bool:
        assert tree == ask(ones) == ask(ones | free)
        return 1, 0
    i, lo, hi = tree
    assert i.bit_count() == 1 and free & i
    p, d = check_tree(lo, ask, free ^ i, ones)
    q, e = check_tree(hi, ask, free ^ i, ones | i)
    return p + q, 1 + max(d, e)


def census():
    stats = dict(tables=0, plateau=0, candidates=0, full_tests=0,
                 nontrivial_trials=0, cofactor_packing=0)
    for n in range(5):
        allbits = (1 << n) - 1
        cube = range(1 << n)
        for table in range(1 << len(cube)):
            def ask(x):
                return bool(table >> x & 1)
            if any(ask(x) and not ask(x | i)
                   for x in cube for i in bits(allbits ^ x)):
                continue
            stats['tables'] += 1
            primes = [x for x in cube if ask(x) and all(not ask(x ^ i) for i in bits(x))]
            for controls in cube:
                data = allbits ^ controls
                live = {c: key for c in subsets(controls)
                        if (key := live_key(ask, c, data)) is not None}
                if any(not (u & ~v) and live[u] != live[v] for u in live for v in live):
                    continue
                stats['plateau'] += 1
                if not ask(data) and ask(controls):
                    for p in primes:
                        if p & data:
                            stats['cofactor_packing'] += 1
                        for pools in repair_pools(ask, allbits, p):
                            assert 1 <= len(pools) <= 2 and all(pools)
                            assert any(not (pool & data) for pool in pools)
                            stats['candidates'] += 1
                w = max((support_size(ask, c, data) for c in live), default=0)
                run = {}
                tree = learn(n, controls.bit_count(), w, ask, run)
                assert tree is not None
                leaves, depth = check_tree(tree, ask, allbits)
                assert depth <= controls.bit_count() + w and leaves <= 1 << depth
                assert all(evaluate(tree, x) == ask(x) for x in cube)
                stats['full_tests'] += len(cube)
                stats['nontrivial_trials'] += bool(run['trials'])
    assert stats['tables'] == 199
    return stats


def medium():
    control = 31
    n, k, w = 12, 5, 3
    active = (1 << n) - 1
    # Three incomparable length-one intervals. One base per singleton.
    labels = [(1, 8, 0b0000111), (2, 8, 0b0011100), (4, 16, 0b1110000)]

    def ask(x):
        c = x & control
        return any((c & p) == p and
                   (bool(c & ~(p | r)) or ((x >> 5) & s).bit_count() >= 2)
                   for p, r, s in labels)

    assert all(ask(x) == example(x) for x in subsets(active))
    live = {c: key for c in subsets(control)
            if (key := live_key(ask, c, active ^ control)) is not None}
    assert len(live) == 6 and len(set(live.values())) == 3
    assert all(live[u] == live[v] for u in live for v in live if not (u & ~v))
    out = {}
    for reversed_bits in (False, True):
        def permutation(x):
            return int(format(x, '012b')[::-1], 2) if reversed_bits else x

        def oracle(x):
            return example(permutation(x))
        report = {}
        tree = learn(n, k, w, oracle, report)
        leaves, depth = check_tree(tree, oracle, active)
        assert all(evaluate(tree, x) == oracle(x) for x in subsets(active))
        assert 1 <= report['trials'] and depth <= k + w
        p0 = minimize(oracle, active)
        pools = repair_pools(oracle, active, p0)
        out['reversed' if reversed_bits else 'forward'] = dict(
            leaves=leaves, depth=depth, words=1 << n,
            first_prime=p0, first_pools=pools[0], first_test=tree[0], **report)
    return out


def separation(t=7):
    assert t >= 7 and t % 2
    m, k, a = 1 << t, 4 * t, (t + 1) // 2
    full = (1 << (m + k)) - 1
    controls = (1 << k) - 1
    data = full ^ controls
    p = [sum(3 << (4 * j + 2 * (u >> j & 1)) for j in range(t)) for u in range(m)]
    r = [0] * m
    load = {i: 0 for i in bits(controls)}
    for i in bits(controls):
        u = next(u for u in range(m) if not (r[u] or p[u] & i))
        r[u] = i
        load[i] += 1
    for u in range(m):
        if not r[u]:
            r[u] = min(bits(controls ^ p[u]), key=load.get)
            load[r[u]] += 1
    assert min(load.values()) > 0 and max(load.values()) < m / 4
    o = [controls ^ p[u] ^ r[u] for u in range(m)]
    s = [sum(1 << (k + (u + j) % m) for j in range(t)) for u in range(m)]
    exceptions = []
    for u in range(m):
        group = [1 << (k + (u + j) % m) for j in range(t)]
        exceptions.append((sum(group[:a]), sum(group[:a-1]) | group[a]))
    for i in bits(controls):
        partner = 1 << ((i.bit_length() - 1) ^ 1)
        for j in bits(controls ^ i ^ partner):
            assert any(p[u] & i and o[u] & j for u in range(m))
        u = r.index(i)
        assert o[u] & partner
    assert all((x & ~y).bit_count() >= 2 for x, y in combinations(p, 2))
    live = {p[u] | extra: u for u in range(m) for extra in (0, r[u])}
    assert len(live) == 2 * m
    assert all(live[x] == live[y] for x in live for y in live if not (x & ~y))
    # Check all controller statuses used in the proof against direct label evaluation.
    @lru_cache(None)
    def status(c):
        answer = None
        for u in range(m):
            if c & p[u] == p[u]:
                if c & o[u]:
                    return True
                assert answer is None
                answer = u
        return answer

    def oracle(x):
        label = status(x & controls)
        if label is None or label is True:
            return bool(label)
        z = x & s[label]
        return z.bit_count() >= a and z not in exceptions[label]

    for i in bits(controls):
        u = r.index(i)
        partner = 1 << ((i.bit_length() - 1) ^ 1)
        assert not oracle(p[u]) and not oracle(p[u] | i)
        assert oracle(p[u] | partner) and oracle(p[u] | partner | i)

    implications = {i: 0 for i in bits(full)}
    count = 0

    def witness(j, pos, neg, omitted):
        nonlocal count
        assert pos & neg == j and not omitted & (pos | neg)
        assert oracle(pos) and all(not oracle(pos ^ i) for i in bits(pos))
        assert not oracle(full ^ neg)
        assert all(oracle(full ^ neg ^ i) for i in bits(neg))
        for i in bits(omitted):
            if implications[i] & j:
                continue
            assert all(not oracle(pos ^ v ^ i) for v in bits(pos))
            assert all(oracle(full ^ neg ^ v ^ i) for v in bits(neg))
            implications[i] |= j
            count += 1

    for u in range(m):
        window = list(bits(s[u]))
        e, f = exceptions[u]
        assert (e & f).bit_count() == a-1
        allowed = [sum(r0) for r0 in combinations(window, a) if sum(r0) not in (e, f)]
        assert all(oracle(p[u] | r0) for r0 in allowed)
        assert all(any((d1 | d2) & ~row == 0 for row in allowed)
                   for d1, d2 in combinations(window, 2))
        # Witness circuit elimination failure on both polarities.
        z = next(bits(s[u] & ~(e | f)))
        d1, d2 = list(bits(e))[:2]
        assert (e ^ d1 ^ z) in allowed and (e ^ d2 ^ z) in allowed
        assert not oracle(p[u] | e)
        ne, nf = s[u] ^ e, s[u] ^ f
        v = next(bits(ne & nf))
        for neg in (ne, nf):
            assert not oracle(p[u] | (s[u] ^ neg))
            assert all(oracle(p[u] | (s[u] ^ neg ^ bit)) for bit in bits(neg))
        assert oracle(p[u] | (s[u] ^ ((ne | nf) ^ v)))
        for j in window:
            outer = next(bits(s[u] & ~(e | f | j)))
            other = list(bits(s[u] & ~(j | outer)))
            selected = j | outer | sum(other[:a-2])
            opposite = (s[u] ^ selected) | j
            witness(j, p[u] | selected, o[u] | opposite,
                    (data ^ s[u]) | r[u])
    for j in bits(controls):
        u = next(u for u in range(m) if p[u] & j)
        competitor_pair = (j.bit_length() - 1) // 2 ^ 1
        neg = j | (1 << (2 * competitor_pair))
        sel = next(sum(w) for w in combinations(bits(s[u]), a)
                   if sum(w) not in exceptions[u])
        witness(j, p[u] | sel, neg, data ^ s[u])
    for i in bits(full):
        closure, pending = i, i
        while pending:
            z = pending & -pending
            pending ^= z
            fresh = implications[z] & ~closure
            closure |= fresh
            pending |= fresh
        assert closure == full
    return dict(t=t, controls=k, data=m, live_words=len(live),
                circuit_failures=2*m,
                prime_count=m * (comb(t, a) - 2 + 2 * t - 1),
                wildcard_load=[min(load.values()), max(load.values())],
                direct_implications=count, closures=len(implications))


if __name__ == '__main__':
    print(json.dumps(dict(census=census(), learner=medium(), separation=separation()),
                     sort_keys=True, indent=2))
