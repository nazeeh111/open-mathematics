"""Check the sufficient condition on repeated runs directly from a rank order.

A run is identified by its first column. The two ends of a straight step
belong to different runs. First differences remove the common additive
constant in comparisons of the vectors W and L.
"""
from collections import Counter
from itertools import pairwise

from samples import EXAMPLES
from shortcuts import Path
from counterexamples import FIRST, SECOND, ROOT


def differences(values):
    return tuple(x - y for x, y in pairwise(values))


def children(path, i):
    below = path.desc[i]
    return below.difference(*(path.desc[j] for j in below))


def cut_values(path):
    upper, lower = {}, {}
    for k in [0] + [i+1 for i in path.charge]:
        w = [path.direction[i] * path.charge[i] * path.crossing(i, k)
             for i in path.charge]
        upper[k] = differences(w)
        lower[k] = differences([v - (i < k) for i, v in zip(path.charge, w)])
    occurrences = Counter(lower.values())
    repeated = {k for k, v in lower.items()
                if occurrences[v] > 1 or v in upper.values()}
    return upper, lower, repeated


def isolated(path):
    """Report all isolated positive steps whose children are all negative."""
    path.check_core()
    upper, lower, repeated = cut_values(path)
    positive = {i for i in path.charge if path.direction[i] == 1}
    for p in sorted(positive):
        direct = children(path, p)
        if direct & positive:
            continue
        group = sorted({p} | direct)
        assert direct and len(group) % 2 == 0
        assert sum(path.charge[i] for i in group) == 0
        flux = [sum(path.charge[i] for i in group if i < k)
                for k in range(path.n)]
        assert all(sum(path.charge[i] * path.direction[i] * path.charge[i]
                       * path.crossing(i, k) for i in group) == flux[k]
                   for k in upper)
        if any(flux[i] and flux[i+1] for i in positive):
            continue
        active = {k for k in lower if flux[k]}
        assert len({upper[k] for k in active}) == 1
        excursions = list(zip(group[::2], group[1::2]))
        for i, j in excursions:
            assert flux[i] == flux[j+1] == 0
            assert all(flux[k] != 0 for k in range(i+1, j+1))
            for q in path.charge:
                if i < q < j:
                    assert q not in positive
                    assert all(q not in ds for ds in path.desc.values())
        bad = [(i, j) for i, j in excursions if p not in (i, j)
               and (path.desc[i] or path.desc[j])]
        duplicate = active & repeated
        if bad:
            assert len(duplicate) >= 2
        if len(direct) > 1 and not bad:
            shortcuts = {(i, j) for i, j, _, _ in path.shortcuts()}
            assert any((i, j) in shortcuts for i, j in excursions)
        yield p, excursions, sorted(active), sorted(duplicate), bad


def replay():
    for label, first, rows in EXAMPLES:
        path = Path(rows, first)
        results = list(isolated(path))
        print(label, results)
        if label == "early blocker":
            assert path.desc[6] and children(path, 6) == {0}
            assert results == [(8, [(6, 8), (16, 18)], [7, 17, 18], [7], [])]
            assert (16, 18) in {(i, j) for i, j, _, _ in path.shortcuts()}
            _, lower, _ = cut_values(path)
            assert not any(lower[7])
            for k in (17, 18):
                assert {i: a for i, a in zip(path.charge, lower[k]) if a} == {
                    6: 1, k-1: -1}
    for rows in (FIRST, SECOND, ROOT):
        p = Path(rows, 1)
        facts = list(isolated(p))
        assert any(bad and len(repeated) > 1 for _, _, _, repeated, bad in facts)
        print("obstruction", p.n, facts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
