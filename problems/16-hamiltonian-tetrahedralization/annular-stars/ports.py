"""Exercise the consecutive-pair construction in the convex-link lemma.

A polygon is a cyclic list of nonnegative integer rim labels. A port is
the unordered pair on one rim edge. Tetrahedra use the two pole labels
P and S plus original rim labels. The proof gives the negative examples.
"""
from collections import Counter
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Run without Python optimization")

P, S = -1, -2


def edges(L):
    return [frozenset(e) for e in zip(L, L[1:]+L[:1])]


def sector(e):
    return e | {P, S}


def col(t, pole=P):
    return t | {pole}


def check(L, pairs, triangles, paths, sectors):
    """Check combinatorics, both pole incidences and the ordered requests."""
    if sectors:
        expected = {sector(e) for e in edges(L)}
    else:
        assert len(triangles) == len(L)-2
        boundary = set(edges(L))
        occurrences = Counter()
        for t in triangles:
            assert len(t) == 3 and t <= set(L)
            occurrences.update(edges(sorted(t)))
        assert boundary == {e for e, n in occurrences.items() if n == 1}
        assert all(x in (1, 2) for x in occurrences.values())
        for a, b in combinations(occurrences, 2):
            i, j = sorted(L.index(z) for z in a)
            assert (a & b) or sum(i < L.index(z) < j for z in b) != 1
        expected = {col(t, pole) for pole in (P, S) for t in triangles}
    cells = [t for path in paths for t in path]
    assert set(cells) == expected and len(set(cells)) == len(cells)
    ends = []
    active = set().union(*pairs)
    for path in paths:
        assert path and all(len(a & b) == 3 for a, b in zip(path, path[1:]))
        if len(path) == 1:
            used = [e for e in active if e | {P} <= path[0]]
            assert len(used) == 2
            ends.append(frozenset(used))
        else:
            a, = [e for e in active if e | {P} <= path[0]]
            b, = [e for e in active if e | {P} <= path[-1]]
            ends.append(frozenset((a, b)))
    assert Counter(ends) == Counter(pairs)


def two_spine(L, pair):
    """Take two contact triangles, with chain fans in the two other arcs."""
    a, b = tuple(pair)
    hull = set(a | b)
    if len(hull) == 3:
        hull.add(min(set(L)-hull))
    Q = [x for x in L if x in hull]
    for i in [0, 1]:
        line = [frozenset(Q[(i+j+d) % 4] for d in range(3)) for j in [0, 2]]
        if all(sum(e <= t for e in pair) == 1 for t in line):
            break
    triangles = set()
    path = []
    for i, t in enumerate(line):
        passive, = [e for e in edges(Q) if e <= t and e not in pair]
        ia, ib = sorted(L.index(x) for x in passive)
        arc = L[ia:ib+1]
        if set(arc[1:-1]) & hull:
            arc = L[ib:]+L[:ia+1]
        chain = [t] + [frozenset((arc[0], arc[j-1], arc[j]))
                       for j in range(len(arc)-1, 1, -1)]
        triangles.update(chain)
        path.extend(col(x, P if i == 0 else S) for x in chain)
        path.extend(col(x, S if i == 0 else P) for x in reversed(chain))
    return triangles, [path]


def layout(L, pairs):
    """Return the pairs as index intervals and one list of exterior gaps."""
    E = edges(L)
    active = sorted(E.index(e) for pair in pairs for e in pair)
    if frozenset([E[active[0]], E[active[1]]]) not in pairs:
        active = active[1:] + active[:1]
    intervals, covered = [], set()
    for a, b in zip(active[::2], active[1::2]):
        assert frozenset((E[a], E[b])) in pairs
        indices = [(a+i) % len(L) for i in range((b-a) % len(L)+1)]
        intervals.append(indices)
        covered.update(indices)
    return intervals, sorted(set(range(len(E)))-covered)


def ladder(L, pairs):
    """One exterior unused edge and at least one interval of length three."""
    m = len(L)
    intervals, gaps = layout(L, pairs)
    assert gaps == [0]
    if len(intervals[0]) == 2 and len(intervals[-1]) >= 3:
        L = [L[1], L[0]] + L[:1:-1]
        intervals, gaps = layout(L, pairs)
    order, sweeps = [], []
    pending = list(range(len(intervals)))
    if len(intervals[0]) >= 3:
        order = [0, 1]+list(range(m-1, 1, -1))
        sweeps = [(0, len(order)-1, intervals[0][-1])]
        pending.remove(0)
    else:
        j = next(i for i, I in enumerate(intervals) if len(I) >= 3)
        assert len(intervals[-1]) == 2
        a = intervals[j][0]
        order = [0, m-1]+list(range(1, a))+[m-2, a]+list(range(m-3, a, -1))
        sweeps = [(0, order.index(m-2), m-2), (order.index(a), m-1, intervals[j][-1])]
        pending.remove(j)
        pending.remove(len(intervals)-1)
    assert sorted(order) == list(range(m))
    E = edges(L)
    chain = [E[order[0]] | E[order[1]]]
    open_ends = E[order[0]] ^ E[order[1]]
    for idx in order[2:-2]:
        chain.append(open_ends | E[idx])
        open_ends ^= E[idx]
    chain.append(E[order[-2]] | E[order[-1]])
    owners = {e: next(i for i, t in enumerate(chain) if E[e] <= t) for e in range(m)}
    paths = []
    for a, b, end in sweeps:
        l, r = owners[order[a]], owners[order[b]]
        paths.append([col(chain[l])] + [col(t, S) for t in chain[l:r+1]]
                     + [col(chain[i]) for i in range(r, owners[end]-1, -1)])
    for j in pending:
        i, t = min(owners[e] for e in intervals[j]), max(owners[e] for e in intervals[j])
        paths.append([col(q) for q in chain[i:t+1]])
    return set(chain), paths


def solve(L, pairs, top=True):
    if len(pairs) == 1:
        if len(L) == 3:
            a, b = tuple(pairs[0])
            c, = set(edges(L)) - set(pairs[0])
            return set(), [[sector(a), sector(c), sector(b)]], True
        return (*two_spine(L, pairs[0]), False)
    E = edges(L)
    intervals, gaps = layout(L, pairs)
    if not gaps:
        assert top
        return set(), [[sector(E[i]) for i in I] for I in intervals], True
    if len(gaps) == 1:
        if len(E) == 2*len(pairs)+1:
            return None
        a, = gaps
        return (*ladder(L[a:]+L[:a], pairs), False)
    # Find a split along the exterior gaps, including the case of a
    # diagonal from between two empty edges to a break between pairs.
    for i, j in combinations(range(len(L)), 2):
        A, B = L[i:j+1], L[j:]+L[:i+1]
        if min(len(A), len(B)) < 4:
            continue
        first = [pair for pair in pairs if pair <= set(edges(A))]
        second = [pair for pair in pairs if pair <= set(edges(B))]
        if not first or not second or len(first)+len(second) != len(pairs):
            continue
        if not (set(range(i, j)) & set(gaps) and set(gaps)-set(range(i, j))):
            continue
        t1, p1, u1 = solve(A, first, False)
        t2, p2, u2 = solve(B, second, False)
        assert not u1 and not u2
        return t1 | t2, p1+p2, False
    raise AssertionError("No separating diagonal")


def main():
    counts = Counter()
    for m in range(3, 13):
        L = list(range(m))
        E = edges(L)
        for k in range(2, m+1, 2):
            for chosen in combinations(E, k):
                for offset in range(1 if k == 2 else 2):
                    A = chosen[offset:]+chosen[:offset]
                    pairs = [frozenset(A[i:i+2]) for i in range(0, k, 2)]
                    answer = solve(L, pairs)
                    if answer is None:
                        counts["exception"] += 1
                    else:
                        check(L, pairs, *answer)
                        counts["lift"] += 1
    expected = sum(2**m-2-comb(m, 2) for m in range(3, 13))
    assert sum(counts.values()) == expected
    assert counts["exception"] == sum(range(5, 13, 2))
    print("Consecutive pairs:", dict(counts), "among", expected, "requests.")


if __name__ == "__main__":
    main()
