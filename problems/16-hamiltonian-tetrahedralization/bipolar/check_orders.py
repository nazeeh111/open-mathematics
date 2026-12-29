"""Exhaust small disks by subsets and compare with the order algorithms."""
from collections import Counter
from itertools import combinations, permutations, product
from orders import Disk, accepts, area, edge, sides, solve
from completion import complete
from optimal import optimize

CASES = (
    ("octahedron", [(0, 0), (9, 0), (0, 9), (2, 2), (5, 2), (2, 5)],
     "013 134 345 035 025 245 124"),
    ("run", [(0, 0), (80, 0), (0, 80), (67, 1), (29, 38), (15, 19),
             (43, 32), (28, 14)],
     "013 025 037 057 126 136 245 246 367 457 467"),
    ("source", [(0, 26), (0, 0), (26, 0), (3, 1), (1, 4),
                (5, 2), (12, 10), (6, 12), (5, 7)],
     "014 026 047 067 123 134 235 256 345 458 478 568 678"),
    ("straight", [(0, 26), (0, 0), (26, 0), (3, 22), (1, 4),
                  (5, 2), (12, 10), (6, 12), (5, 7)],
     "014 023 034 125 145 236 256 347 367 458 478 568 678"),
    ("change", [(0, 0), (26, 0), (0, 26), (5, 7), (7, 11), (1, 22), (12, 2)],
     "016 025 035 036 125 145 146 345 346"),
)


def powerset(seq):
    seq = tuple(seq)
    for i in range(len(seq) + 1):
        for L in combinations(seq, i):
            yield set(L)


def red_sets(d):
    x, y, z = d.F
    for S in powerset(set(d.sites) - set(d.F)):
        yield {x, z} | S


def connected(d, R, E):
    for S in (R, set(d.sites) - R):
        reached = {min(S)}
        old = 0
        while old < len(reached):
            old = len(reached)
            for a, b in E:
                if a in S and b in S and (a in reached or b in reached):
                    reached.update((a, b))
        if reached != S:
            return False
    return True


def cuts(d, R, rank, E):
    return all((a in R) == (b in R) or (a in R) == (rank[a] < rank[b])
               for a, b in E)


def mono(t, R):
    return len({i in R for i in t}) == 1


def compatible(d, R, rank, G):
    for v in d.sites:
        k = sum(1 for w in d.N[v] if edge(v, w) in G and
                (rank[w] < rank[v]) == (v in R))
        if k > 1:
            return False
    return True


def direct(d, R, rank=None, isolated=False, allowed=None):
    if allowed is None:
        allowed = d.free
    for i, t in enumerate(d.T):
        if not mono(t, R):
            continue
        root = None
        if rank is not None:
            root = (max if t[0] in R else min)(t, key=rank.__getitem__)
        ok = False
        for e in sides(t):
            j, = set(d.inc[e]) - {i}
            if mono(d.T[j], R):
                if isolated:
                    return False
            elif e in allowed and (root is None or root in e):
                ok = True
        if not ok:
            return False
    return True


def angular(d, R, rank):
    def convex(V):
        return (len(set(V)) == len(V) and
                all(area(d.P, a, b, w) > 0
                    for a, b in zip(V, V[1:] + V[:1])
                    for w in V if w not in (a, b)))

    for v, L in enumerate(d.star):
        earlier = {w for w in L if (rank[w] < rank[v]) == (v in R)}
        k = len(earlier)
        if k < 2:
            continue
        start, = (i for i, w in enumerate(L) if w in earlier
                  and L[i - 1] not in earlier)
        rays = [L[(start + i) % len(L)] for i in range(-1, k + 1)]
        def piece(Q):
            if len(Q) == 2:
                return True
            return ((Q[0] in R) != (v in R) or (Q[-1] in R) != (v in R)) and \
                all(edge(v, w) in d.free for w in Q[1:-1]) and convex([v] + Q)
        if not any(piece(rays[:j + 1]) and piece(rays[j:]) for j in range(1, k+1)):
            return False
    return True


def hull(d, H):
    for v in set(d.sites) - set(d.F):
        N = [w for w in d.N[v] if edge(v, w) in H]
        if len(N) < 3:
            return False
        if any(all(area(d.P, v, w, u) <= 0 for u in N) for w in N):
            return False
    return True


def forest(H, R, n):
    classes = list(range(n))
    for a, b in H:
        if (a in R) != (b in R):
            continue
        if classes[a] == classes[b]:
            return False
        classes = [(classes[a] if c == classes[b] else c) for c in classes]
    return True


def completions(d, R, G):
    # Independent enumeration of every retained superset. For a connected
    # coloring, the forest condition is equivalent to every region mixed.
    for S in powerset(d.E - G):
        H = G | S
        if forest(H, R, d.n) and hull(d, H):
            yield H


def orders(d, G):
    x, y, z = d.F
    for perm in permutations(set(d.sites) - set(d.F)):
        rank = d.order((x, z) + perm + (y,), G)
        if rank is not None:
            yield rank


def verify_model(n, C, expected):
    result = solve(n, C)
    assert (result is None) == (not expected)
    if result is not None:
        assert result in expected


def verify_case(name, P, triangles):
    totals = Counter()
    T = [(0, 1, 2)] + [tuple(map(int, w)) for w in triangles.split()]
    for F in permutations(range(3)):
        d = Disk(P, F, T)
        G = d.protected()
        colors = list(red_sets(d))
        valid = [R for R in colors if connected(d, R, d.E)]
        feasible = [R for R in valid if direct(d, R)]
        optimal = {}
        for R in valid:
            H = next(completions(d, R, G), None)
            if H:
                optimal[frozenset(R)] = (sum(mono(t, R) for t in T), len(H-G))
        totals['direct'] += len(feasible)
        totals['completions'] += len(optimal)
        matched = set()
        full = set()
        for rank in orders(d, d.E):
            totals['orders'] += 1
            ideals = [R for R in valid if cuts(d, R, rank, d.E)]
            expect = (
                [R for R in ideals if direct(d, R)],
                [R for R in ideals if direct(d, R, rank)],
                [R for R in ideals if direct(d, R, isolated=True)],
                [R for R in ideals if angular(d, R, rank)]
            )
            clauses = [d.direct(rank), d.direct(rank, incident=True),
                       d.isolated(rank), d.fans(rank)]
            assert len(ideals) == sum(cuts(d, R, rank, d.E) for R in colors)
            for index, (C, targets) in enumerate(zip(clauses, expect)):
                assert [R for R in colors if accepts(C, R)] == targets
                if index:
                    verify_model(d.n, C, targets)
            short = d.fans(rank, cap=1)
            assert [R for R in colors if accepts(short, R)] == expect[1]
            matched.update(map(frozenset, expect[1]))
            candidates = [frozenset(R) for R in ideals
                          if compatible(d, R, rank, G) and frozenset(R) in optimal]
            full.update(candidates)
            ans = complete(d, rank, G)
            assert bool(candidates) == (ans is not None)
            if ans:
                cost, R, H = ans
                assert cost == min(optimal[S] for S in candidates)
                assert frozenset(R) in candidates and G <= H
                assert hull(d, H) and forest(H, R, d.n)
                assert cost == (sum(mono(t, R) for t in T), len(H-G))
                totals['successful'] += 1
        assert matched == set(map(frozenset, feasible))
        assert full == set(optimal)
        seen = set()
        with_core = [R for R in valid if connected(d, R, G) and frozenset(R) in optimal]
        for rank in orders(d, G):
            totals['core orders'] += 1
            C = d.core(rank, G)
            expected = [R for R in with_core if cuts(d, R, rank, G)]
            assert [R for R in colors if accepts(C, R)] == expected
            verify_model(d.n, C, expected)
            W = [0 if i == d.cap else (i*i+7*i+3) % 17 for i in range(len(T))]
            ans = optimize(d, rank, G, W)
            assert (ans is None) == (not expected)
            if ans:
                assert ans[1] in expected
                assert ans[0] == min(sum(w for w, t in zip(W, T) if mono(t, R))
                                     for R in expected)
            seen.update(map(frozenset, expected))
        assert seen == set(map(frozenset, with_core))
        totals['core'] += len(seen)
        # Check the theorem without full retained stars at irregular sites
        # wherever the graph on the nonfree edges itself is bipolar.
        if G != d.S:
            for rank in orders(d, d.S):
                C = d.core(rank, d.S)
                for R in colors:
                    expected = cuts(d, R, rank, d.S) and (
                        next(completions(d, R, d.S), None) is not None)
                    assert accepts(C, R) == expected
                totals['extra'] += 1
    print(name, dict(totals), flush=True)


if __name__ == '__main__':
    for case in CASES:
        verify_case(*case)
