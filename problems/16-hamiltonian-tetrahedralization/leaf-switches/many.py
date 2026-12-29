"""Check disjoint supports and all local joins on the many-contour family."""

from collections import defaultdict
from itertools import combinations
from examples import many
from check import Sphere, components


def test(r):
    data, groups = many(r)
    S = Sphere(*data)
    assert len(S.vertices) == 46*r - 20
    curves = components(S.initial)
    assert len(curves) == 2*r
    curve = {i: j for j, G in enumerate(curves) for i in G}
    links = {j: set() for j in range(len(curves))}
    used, simultaneous = set(), set()
    for group in groups:
        options = []
        marks = {}
        H = defaultdict(set)
        all_stars = set()
        pair = None
        for left, middle, leaf in group:
            assert leaf not in S.blue and leaf not in S.rim
            assert len(S.adj[leaf]) == 4
            x, = S.adj[leaf] - S.blue
            assert S.adj[leaf] - {x} - S.adj[x] == {middle}
            assert leaf in S.adj[left] and x in S.adj[left]
            all_stars.update(S.around[leaf])
            for v in (left, middle):
                assert v in S.blue and v not in S.rim
                star = S.around[v]
                assert len(star) == 5 and len(S.adj[v] & S.blue) == 2
                target = {curve[i] for i in star}
                assert len(target) == 2 and (pair is None or pair == target)
                pair = target
                t, = [i for i in star if set(S.T[i]) & S.blue == {v}]
                a, b = sorted(set(S.T[t]) - {v})
                H[a].add(b)
                H[b].add(a)
                marks[v] = (a, b)
                all_stars.update(star)
                options.append({v})
            assert leaf in marks[left] and x in marks[left]
            for b in S.adj[leaf] & S.adj[x]:
                if b in marks:
                    options.append({b, leaf})
        A, C = components(H)
        if group[0][2] not in A:
            A, C = C, A
        assert all(len(U) == 4 and
                   sum(len(H[v]) for v in U) == 6 for U in (A, C))
        assert all(leaf in A and set(marks[mid]) <= C for _, mid, leaf in group)
        # Three leaves compete for at most one slot on A and one on C.
        support = set(all_stars)
        for delta in options:
            graph, missing = S.arcs(S.blue ^ delta)
            assert len(missing) == 1
            omission, = missing
            support.update(S.dual[omission])
            assert len(components(graph)) == 2*r-1
        support.discard(S.f)
        assert not used & support
        used.update(support)
        i, j = pair
        assert i != j and i not in links[j]
        links[i].add(j)
        links[j].add(i)
        simultaneous.update((group[0][0], group[0][2]))
    assert len(groups) == 2*r-1 and len(components(links)) == 1
    graph, miss = S.arcs(S.blue ^ simultaneous)
    assert len(miss) == 2*r-1 and len(components(graph)) == 1
    assert not any(S.dual[i] & miss for i in miss)
    print(r, 'pieces,', len(S.vertices), 'sites,', len(curves),
          'contours,', len(groups), 'disjoint groups')


if __name__ == '__main__':
    for r in (1, 2, 3, 4, 6, 10):
        test(r)
