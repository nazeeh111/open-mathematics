"""Finite independent checks of pieces.tex §§1-5. Run with Python 3.10+ and -B."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import json

CODE = Path(__file__).resolve().parent
import batch
import by_rank
import prefix


def require(condition, *context):
    if not condition:
        raise AssertionError(context)


def subsets(mask):
    p = mask
    while p:
        yield p
        p = (p - 1) & mask
    yield 0


def atoms(mask):
    return tuple(1 << i for i in range(mask.bit_length()) if mask >> i & 1)


def brute_force(n, values, margin):
    """Minimize group budget by *all subsets*, then recurse on every assignment.

    The rank criterion is the same recurrence as in the paper but the
    minimization over all possible tree roots is independent of its algorithm.
    No ordering of candidates by influence is used.
    """
    all_bits = (1 << n) - 1

    @lru_cache(None)
    def minimum(mask, ones):
        free = all_bits ^ mask
        rows = [w | ones for w in subsets(free)]
        if len({values[w] for w in rows}) == 1:
            return 0, 0
        rank = n
        for a in atoms(free):
            left = minimum(mask | a, ones)[0]
            right = minimum(mask | a, ones | a)[0]
            rank = min(rank, max(left, right) + (left == right))
        if rank == 1:
            return 1, 0
        scores = {a: sum(values[w] != values[w ^ a] for w in rows)
                  for a in atoms(free)}
        best = free.bit_count()
        for p in subsets(free):
            if not p or p.bit_count() >= best:
                continue
            if any(scores[i] - scores[j] < len(rows) * margin
                   for i in atoms(p) for j in atoms(free ^ p)):
                continue
            best = min(best, p.bit_count() + max(minimum(mask | p, ones | x)[1]
                                                 for x in subsets(p)))
        return rank, best

    return minimum(0, 0)


def inspect_tree(n, tree, values):
    def inspect(v, available, rows):
        if type(v) == bool:
            require(all(values[x] == v for x in rows), 'wrong leaf', rows)
            return 0, 0, 1
        i, left, right = v
        require(i in atoms(available), 'invalid or repeated test', i)
        r0, d0, s0 = inspect(left, available ^ i, [x for x in rows if not x & i])
        r1, d1, s1 = inspect(right, available ^ i, [x for x in rows if x & i])
        return max(r0, r1) + (r0 == r1), 1 + max(d0, d1), s0 + s1
    return inspect(tree, (1 << n) - 1, range(1 << n))


def check_group_search():
    examined = Counter()
    budgets = Counter()
    orders = {}
    for n in (3, 4):
        words = range(1 << n)
        bits = tuple(1 << i for i in range(n))
        def increasing(values):
            return all(values[x] <= values[x | i] for x in words for i in bits if not x & i)

        if n == 3:
            targets = {tuple(bool(k >> x & 1) for x in words) for k in range(1 << (1 << n))}
        else:
            targets = set()
            for k in range(1 << (1 << n)):
                v = tuple(bool(k >> x & 1) for x in words)
                if increasing(v):
                    targets.add(v)
                    targets.add(tuple(v[x ^ 5] for x in words))
            require(sum(map(increasing, targets)) == 168, 'four-bit coverage')
        for v in sorted(targets):
            examined[f'{n}_bit_targets'] += 1
            unate = any(increasing([v[x ^ signs] for x in words]) for signs in words)
            if unate:
                _, joint = by_rank.training(n, iter([(x, v[x]) for x in words]).__next__, len(words))
            for gamma in (Q(1, 1 << (n-1)), Q(1, 2), Q(1, 1)):
                rank, b = brute_force(n, v, gamma)
                budgets[f'n={n} r={rank} b={b}'] += 1
                asks = []

                def oracle(x):
                    asks.append(x)
                    return v[x]

                hypothesis, record = prefix.queries(n, 1, b, Q(1, 8), gamma, oracle)
                require(asks == orders.setdefault(n, list(asks)), 'query order depended on target')
                require(len(asks) == 1 << n, 'wrong whole cube count')
                for channel in (('queries', 'examples') if unate else ('queries',)):
                    if channel == 'examples':
                        # Exhausting the cube tests the empirical estimator without a random draw.
                        limits = by_rank.Limits(n, 1, Q(1, 8))
                        hypothesis, record = prefix.search(
                            limits, b, prefix.conditional_from_examples(joint))
                    require(hypothesis is not None, 'missed group promise', n, v, b, gamma)
                    actual = inspect_tree(n, hypothesis, v)
                    require(actual == tuple(record[i] for i in ('rank', 'depth', 'leaves')),
                            'reported tree statistics', v)
                    require(rank <= actual[0] <= 1+b and actual[1] <= n,
                            'output rank or depth', n, v, b, actual)
                    require(record['faces'] <= (2*4**b+1)//3, 'visit recurrence', record)
                    examined[channel] += 1
                    if b:
                        examined['nontrivial_' + channel] += 1
    return dict(counts=dict(examined), budgets=dict(budgets))


def check_conditional_collisions():
    """All maps collapsing exactly one pair, 15 maps total.

    A majority are injective on every prescribed four-name set. Conditioning
    on at most one pin then testing one free bit uses at most four names.
    """
    n, q = 6, 5
    words = range(1 << n)
    cube = range(1 << q)
    bits = atoms((1 << n)-1)
    maps = []
    for i, j in combinations(range(n), 2):
        row = list(range(q))
        row.insert(j, i)
        maps.append(tuple(row))
    counts = Counter()
    orders = []
    for code in range(16):
        values = tuple(bool(code >> ((x & 1) + ((x >> 4) & 2)) & 1) for x in words)
        calls = []

        def ask(x):
            calls.append(x)
            return values[x]

        tables, used = batch.observe(((h, cube, cube) for h in maps), ask)
        require(used == len(calls) == len(set(calls)), 'repeated oracle call')
        if not orders:
            orders.extend(calls)
        require(calls == orders, 'answer-dependent queries')
        view = prefix.conditional_from_queries(tables)
        for fixed in (0, *bits):
            for ones in subsets(fixed):
                rows = [x for x in words if x & fixed == ones]
                influence, mass = view(fixed, ones)
                for i in bits:
                    if i & fixed:
                        require(influence(i) == 0, 'pinned coordinate')
                        continue
                    true_score = Q(sum(values[x] != values[x ^ i] for x in rows), len(rows))
                    require(influence(i) == true_score, 'bucket conditional flip', code, fixed, ones, i)
                    counts['influences'] += 1
                    for answer in (0, i):
                        for label in (False, True):
                            target = Q(sum(x & i == answer and values[x] == label for x in rows), len(rows))
                            require(mass(i, answer, label) == target, 'bucket conditional joint')
                            counts['masses'] += 1
    return dict(counts)


def check_thresholds():
    tested = 0
    for n in (1, 2, 4, 8, 16):
        for rank in range(1, n+1):
            for budget in {0, 1, n//2, n}:
                for eps in (Q(1, 8), Q(31, 32), Q(2, 129)):
                    for gamma in (Q(1, 1), Q(3, 17), Q(1, 256)):
                        local, overall = prefix.settings(n, rank, budget, eps, gamma)
                        require(overall.depth >= local.depth + 3*budget)
                        require(overall.width >= local.width)
                        require(overall.tau * 2**budget <= min(local.tau, gamma/4))
                        require(overall.mass * 2**budget <= local.mass)
                        for cap in (local, overall):
                            p = 2**cap.r * Q(3, 4)**(32*cap.depth)
                            require(p <= cap.tau/8)
                            require(cap.width * p <= cap.mass/64)
                            require((2**cap.r * Q(3, 4)**cap.depth) <= cap.eps/16)
                        tested += 1
    return tested


def check_family():
    tested = 0
    # Exact values distinguish the two majority orbits.
    for t in range(8, 65):
        r = 2*t+2
        m = comb(2*t, t)
        a = Q(1, 2**(2*r-1))
        e = Q(comb(2*r-2, r-1), 2**(2*r-2))
        high_control = (Q(1, 2)-a/8)/4
        early_maj = Q(7, 8)*(e-a/4)
        late_maj = Q(7, 8)*(e+a/4)
        w = Q(1, 4)
        address = Q(m, 4*2**(2*t))
        data = Q(1, 4*2**(2*t))
        outer = Q(7, 8)*a
        margin = Q(1, 32*r)
        alpha = Q(1, 512*2**(3*(r+7)))
        require(high_control - late_maj > 2*alpha)
        require(early_maj - outer*max(w, address, data) >= margin)
        require(min(w, address) - data >= margin)
        require(data*outer == Q(7, 4*2**(3*r)) > 3*alpha)
        require(Q(1, 2**(3*r+1)) > 3*alpha)
        tested += 1
    return tested


if __name__ == '__main__':
    inputs = [CODE / f'{p}.py' for p in ('batch','by_rank','prefix','pruning','sampling')]
    hashes = {p.name: sha256(p.read_bytes()).hexdigest() for p in inputs}
    print(json.dumps(dict(inputs=hashes, grouped=check_group_search(),
                          conditional=check_conditional_collisions(),
                          constants=check_thresholds(), family=check_family()), indent=2, sort_keys=True))
