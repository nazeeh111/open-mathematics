"""Fully specified examples, including nontrivial pruning and interior prices."""
from collections import Counter
import json

from moves import around, ballot, compile_tree, learn, sweep
from primes import bits, recover
from trees import predict, verify


def check(f, n, k, w, b=1, slack=0, W=None, *, direct=False):
    # The learner receives the query function, dimensions and numerical bounds only.
    counts, transcript = Counter(), []

    def oracle(x):
        assert 0 <= x < 1 << n
        y = int(f(x))
        transcript.append((x, y))
        return y

    t = learn(oracle, n, k, w, b, slack, W, counts=counts, direct=direct)
    assert all(int(f(x)) == y for x, y in transcript)
    assert counts["queries"] == len(transcript)
    depth, leaves = verify(t, n, f)
    assert depth <= k+w
    assert all(predict(t, x) == f(x) for x in range(1 << n))
    assert counts["queries"] <= (n+1) * leaves
    return t, dict(counts, depth=depth, leaves=leaves, words=1 << n)


def four(x):
    # Low four bits are selectors. The next four are data.
    mask = x & 15
    return int(mask.bit_count() >= 3 or bool(mask & (x >> 4)))


def four_case():
    tree, counts = check(four, 8, 4, 2, 2, 1)
    assert counts["walks"] and counts["fallback_success"]
    primes = recover(four, 8, 6, Counter())
    assert set(primes) == {17, 34, 68, 136, 7, 11, 13, 14}
    routes = {p: tuple(list(around(primes, p, 2).values())[:5]) for p in primes}
    votes = ballot(routes, primes[0], 16)
    assert 2 * sum(votes[i] for i in [1,2,4,8]) >= 4 * 5**16
    # Also check the shorter prefix against explicit walk sequences.
    tally = Counter()
    frontier = [(primes[0], ())]
    for _ in range(5):
        frontier = [(q, added + tuple(bits(q & ~p))) for p, added in frontier
                    for q in routes[p]]
    for _, added in frontier:
        tally.update(added)
    assert len(frontier) == 3125 and ballot(routes, primes[0], 5) == tally
    return dict(counts, all_walks=5**16, short_walks=len(frontier),
                root=primes[0], routes=routes, votes=[votes[1 << i] for i in range(8)],
                tree=tree)


def overlapping():
    # Three selectors, switch, shared bit and three private triples.
    # Outside the singletons, zero below the layer and one above it.
    blocks = [(7 << (5+3*i)) | 16 for i in range(3)]

    def target(x):
        mask = x & 7
        if mask.bit_count() != 1:
            return int(bool(mask))
        subset = blocks[mask.bit_length()-1] & x
        return int(bool(subset) if x & 8 else subset == blocks[mask.bit_length()-1])

    primes = recover(target, 14, 8, Counter())
    p, q = 1 | blocks[0], 2 | blocks[1]
    path = sweep(primes, p, q)
    assert path == [p ^ 16, 3, q ^ 16]
    for z in (path[0], path[-1]):
        assert (z & 15).bit_count() * 2 < z.bit_count()
    _, stats = check(target, 14, 4, 4, 2, 1)
    assert stats["interior"] and stats["merged"]
    return dict(stats, prices=path, left=p, right=q)


def pruning():
    # Two selectors, one switch, two sixteen-bit blocks.
    # Each rule drops its first conjunct when the switch is high.
    n, k, w = 35, 3, 16
    # Name one data bit first so that its tiny isolated vote is pruned
    # before the successful selector is processed at rank one.
    blocks = [(32767 << 4) | 1, 65535 << 19]

    def f(x):
        s = (x >> 1) & 3
        if s in (0, 3):
            return int(bool(s))
        mask = blocks[s-1]
        if x & 8:
            mask ^= mask & -mask
        return int(x & mask == mask)

    given = [6]
    for i, mask in enumerate(blocks):
        given.extend((mask | (2 << i), (mask & (mask-1)) | 8 | (2 << i)))
    given.sort(key=lambda x: (x.bit_count(), x))
    assert all(f(p) and not any(f(p ^ i) for i in bits(p)) for p in given)
    # This case tests the compiler given its list. Directly check both corners
    # of each produced leaf against the separate function, covering 2^35 words.
    counts = Counter()
    tree = compile_tree(given, k, w, 1, 0, w, counts)
    depth, leaves = verify(tree, n, f)
    assert depth <= k+w and counts["pruned"] > 0 and counts["merged"] > 0, counts
    return dict(counts, depth=depth, leaves=leaves, covered=1 << n)


def local_conditions():
    """Neither global condition suffices at this nine-bit address."""
    from check_all import address, related
    from primes import subsets

    def f(x):
        choice = x & 3
        if choice in (0, 3):
            return int(choice == 3)
        if choice == 2:
            return (x >> 8) & 1
        selected = (x >> 2) & 7
        return int(selected == 7 or bool(selected & (x >> 5)))

    labels = tuple(map(f, range(512)))
    live = address(labels, 511, 31)
    assert len(live) == 14 and max(map(len, live.values())) == 2
    width, slack = {}, {}
    for a in live:
        width[a] = len(set().union(*(live[z] for z in related(live, a))))
        slack[a] = max(t.bit_count() for t in subsets(31 ^ a)
                       if all(a | x in live for x in subsets(t) if x.bit_count() <= 2))
        assert width[a] <= 2 or slack[a] <= 1
    assert (width[5], slack[5]) == (3, 1)
    assert (width[2], slack[2]) == (1, 3)
    sparse, stats = check(f, 9, 5, 2, 2, 1)
    cube, other = check(f, 9, 5, 2, 2, 1, direct=True)
    assert sparse == cube and stats["queries"] <= 150 and other["queries"] <= 150

    # With an all-control address there need not be any live setting.
    for height in (0, 1):
        t = learn(lambda x: x, 1, 1, 0, max(1, height), max(0, height-1))
        assert verify(t, 1, lambda x: x) == (1, 2)
    return dict(live=len(live), counts=stats, direct_queries=other["queries"],
                shapes=sorted(set((width[a], slack[a]) for a in live)),
                identity=[1, 2])


def interior_count():
    # A direct cross-check on a growing family, independently of the learner.
    # The two private blocks must have a mixed prime, or both endpoints suffice.
    cases = Counter()
    for u in range(2, 10):
        for v in range(2, 10):
            first = (1 << u) - 1
            last = ((1 << v) - 1) << u
            for i in range(1, u):
                for j in range(1, v):
                    middle = ((1 << i)-1) | (((1 << j)-1) << u)
                    primes = (first, last, middle)
                    chain = sweep(primes, first, last)
                    # The strict comparison says that the middle line
                    # owns an open interval of prices, so the grid must see it.
                    if i*v+j*u < u*v:
                        assert middle in chain
                        cases["strict"] += 1
                    elif i*v+j*u > u*v:
                        assert middle not in chain
                        cases["above"] += 1
                    else:
                        cases["tie"] += 1
                    cases["interior"] += int(middle in chain)
    return dict(cases)


if __name__ == "__main__":
    print(json.dumps(dict(walk=four_case(), prices=overlapping(), mixed=local_conditions(),
                          pruning=pruning(), three_terms=interior_count()),
                     sort_keys=True, indent=2))
