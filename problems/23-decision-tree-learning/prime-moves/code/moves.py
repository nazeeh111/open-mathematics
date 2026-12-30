"""Deterministic learner for increasing functions with a hidden address.

learn(oracle, n, k, w, b, slack) needs no roles or partition. For a
height-h promise take b=h, slack=h-1. For the interval promise take
b=1, slack=0. Optional wider interval bound W is independent of w.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import factorial

from primes import Cones, bits, recover, restrict, subsets, support
from trees import inspect


def around(primes, p, b):
    """Pick one destination for each possible *new* name, using at most b."""
    result = {}
    for q in primes:
        add = q & ~p
        if add.bit_count() <= b:
            for i in bits(add):
                result.setdefault(i, q)
    return result


def ballot(routes, start, steps):
    """One vote per added name at each step of every walk.

    After j steps the frontier records path counts. Each vote on the next
    step is repeated for all completions of that path, even if several paths
    reach the same prime or choose the same destination.
    """
    m = len(routes[start])
    frontier, votes = Counter({start: 1}), Counter()
    repeat = m ** steps
    for _ in range(steps):
        repeat //= m
        following = Counter()
        for p, copies in frontier.items():
            assert len(routes[p]) == m
            for q in routes[p]:
                following[q] += copies
                for i in bits(q & ~p):
                    votes[i] += copies * repeat
        frontier = following
    assert sum(frontier.values()) == m ** steps
    return votes


def sweep(primes, p, q):
    """One representative of each attainable count pair at integer prices."""
    if p == q:
        return []
    u, v = p & ~q, q & ~p
    prices = {}
    for prime in primes:
        if not prime & ~(p | q):
            x = prime & (u | v)
            pair = ((x & u).bit_count(), (x & v).bit_count())
            prices[pair] = min(prices.get(pair, x), x)
    base = u.bit_count() + 1
    scale = base * base
    records = []
    for price in range(base, scale * (v.bit_count() + 1) + 1):
        key = min(prices, key=lambda ab: (price * ab[0] + scale * ab[1], ab))
        x = prices[key]
        if not records or x != records[-1]:
            records.append(x)
    assert records[0] == u and records[-1] == v
    for x, y in zip(records, records[1:]):
        assert (x & u).bit_count() > (y & u).bit_count()
        assert (x & v).bit_count() < (y & v).bit_count()
    return records


def menus(primes, p, m, counts):
    """A list for each of m distinct relevant names, grouped by name."""
    records = {}
    for y in list(bits(support(primes)))[:m]:
        q = next(q for q in primes if q & y)
        if q not in records:
            records[q] = sweep(primes, p, q)
            counts["sweeps"] += int(q != p)
            counts["interior"] += max(0, len(records[q]) - 2)
        blocks = {y, p}
        for x in records[q]:
            blocks.update((x & (p & ~q), x & (q & ~p)))
        blocks.discard(0)
        assert max(Counter(t.bit_count() for t in blocks).values()) <= 4
        yield sorted(blocks)


def small_face(primes, width):
    """Find at most 2w+1 names hitting every remaining valid address."""
    names = support(primes)
    assert names.bit_count() > width
    while names.bit_count() > 2 * width + 1:
        i = names & -names
        lower = restrict(primes, i, 0)
        primes = lower if support(lower).bit_count() > width else restrict(primes, i, i)
        names = support(primes)
        assert names.bit_count() > width
    return names


def fallback(primes, fixed, limit, width, counts):
    """Search for at most limit further common tests. Never write discovery pins."""
    stack = [(fixed, limit)]
    while stack:
        guess, remaining = stack.pop()
        counts["fallback_states"] += 1
        part, tree = inspect(primes, guess, width, width)
        if tree is not None:
            return tree
        if remaining and part is not None:
            for i in bits(small_face(part, width)):
                stack.append((guess | i, remaining - 1))
    return None


def compile_tree(primes, k, w, b, slack, W, counts):
    """Work with global guesses A, merging contributions before pruning.

    Ranks share denominator unit**rank. This makes every transition exact.
    """
    m = 2 * W + 1
    unit = factorial(k) * m ** (4 * k)
    layers = [defaultdict(int) for _ in range(k + 1)]
    layers[0][0] = 1
    for rank, layer in enumerate(layers):
        denom = unit ** rank
        r = k - rank
        assert sum(layer.values()) <= (68 + 8 * b) ** rank * denom
        for guess in sorted(layer):
            credit = layer[guess]
            if credit * (1 << (k + 1)) < denom:
                counts["pruned"] += 1
                continue
            counts["states"] += 1
            part, tree = inspect(primes, guess, 2 * W, r + w)
            if tree is not None:
                return tree
            if part is None or not r or max(t.bit_count() for t in part) > r + w:
                counts["rejected"] += 1
                continue

            def send(add, amount):
                j = add.bit_count()
                assert j and j <= r and not guess & add and amount > 0
                nxt = layers[rank + j]
                key = guess | add
                counts["merged"] += int(key in nxt)
                nxt[key] += amount
                counts["arrows"] += 1

            routes = {}
            for p in part:
                neighbors = around(part, p, b)
                if len(neighbors) < m:
                    break
                routes[p] = tuple(list(neighbors.values())[:m])
            else:
                counts["walks"] += 1
                votes = ballot(routes, part[0], 4 * r)
                div = r * m ** (4 * r)
                assert unit % div == 0 and sum(votes.values()) <= 4 * b * div
                for i, amount in votes.items():
                    send(i, credit * 2 * amount * (unit // div))
                continue

            counts["small"] += 1
            # Try the interval alternative first in the sense of registering
            # its transfers. No transfer is processed in the present rank.
            for menu in menus(part, p, m, counts):
                for block in menu:
                    j = (block.bit_count() + 1) // 2
                    if j <= r:
                        for choice in combinations(bits(block), j):
                            send(sum(choice), 2 * credit * (unit ** j // m))

            pool = list(bits(p | sum(neighbors)))
            assert len(pool) <= r + w + 2 * W
            for j in range(min(r, len(pool)) + 1):
                for selected in combinations(pool, j):
                    tree = fallback(primes, guess | sum(selected), min(r - j, slack),
                                    w, counts)
                    if tree is not None:
                        counts["fallback_success"] += 1
                        return tree
    return None


def learn(oracle, n, k, w, b=1, slack=0, W=None, *, counts=None, direct=True):
    """Return an ordinary tree, or None on failure. Input integers are nonnegative.

    Tree format: 0 or 1 at a leaf. At a node use (one-bit mask, low, high).
    The caller must supply an increasing Boolean oracle accepting bit masks.
    direct=False always exercises sparse polynomial recovery on nonconstants.
    """
    W = w if W is None else W
    if min(n, k, w, slack) < 0 or b < 1 or W < w:
        raise ValueError("Require n,k,w,slack >= 0, b >= 1 and W >= w")
    if counts is None:
        counts = Counter()
    k, w, W = (min(n, a) for a in (k, w, W))
    b, slack = min(max(1, n), b), min(k, slack)
    ask = Cones(oracle, n, counts)
    primes = recover(ask, n, k + w, counts, direct=direct)
    if primes is None:
        return None
    counts["primes"] = len(primes)
    return compile_tree(primes, k, w, b, slack, W, counts)
