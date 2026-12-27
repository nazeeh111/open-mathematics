"""Test both choices of boundary cuts against the original rank certificates.

The calculations below use zero-based columns. The interior is rematched
independently, so a substitution must also provide a checked weave of the
whole path, including all incidences at the two omitted leaf steps.
"""

from collections import Counter
from itertools import combinations, pairwise

from cancellation import SAMPLES, check_weave, weave
from excursions import children
from shortcuts import Path, physical


def active(path):
    return all(
        path.height[k] == int(path.direction[k] < 0)
        - 2*path.direction[k]*e*path.crossing(k, k)
        and sum(path.charge[h] for h in path.desc[k])
        == (-e if path.direction[k] > 0 else 0)
        for k, e in path.charge.items()
    )


def interior(path, i, j):
    short = Path([row[i+1:j+1] for row in path.rows], -1)
    inside = all(path.crossing(k, i+1) == path.crossing(k, j) == 0
                 for k in path.charge if i < k < j)
    full = all(path.crossing(k, i) == path.crossing(k, j+1) == 0
               for k in path.charge if i <= k <= j)
    assert active(short) == inside
    return short, inside, full


def lift_interior(path, i, j, short, outer):
    inner_pairs, free = weave(short)
    lifted = [(i+1+a, i+1+b) for a, b in inner_pairs]
    stack = []
    for k in [i] + [i+1+a for a in free] + [j]:
        assert path.height[k] == 1
        if stack and path.charge[stack[-1]] == -path.charge[k]:
            lifted.append((stack.pop(), k))
        else:
            stack.append(k)
    assert len(stack) == 1 and path.charge[stack[0]] == outer.charge[i]

    def old(k):
        return k if k < i else stack[0] if k == i else k+j-i

    pairs, _ = weave(outer)
    lifted.extend((old(a), old(b)) for a, b in pairs)
    check_weave(path, lifted)


def visits(path):
    """Compare the two terminal counts without adding a physical hinge."""
    top, bottom = path.rows
    phase = [t * (1 if x > y else -1)
             for x, y, t in zip(top, bottom, path.direction)]
    leaves = {x for x in path.charge if not path.desc[x]}
    for p, below in path.desc.items():
        if not below or not below <= leaves:
            continue
        arms = set()
        for i, j in pairwise(sorted(below | {p})):
            if p in (i, j):
                continue
            contacts = [v for v in (p, p+1)
                        if path.contains(v, i+1) and path.contains(v, j)]
            assert len(contacts) == 1

            def count(rank):
                return sum(phase[k] for k in range(i+1, j+1) if top[k] < rank)

            assert count(top[0]) == count(top[-1])
            legal = physical([row[:i+1] + row[j+1:] for row in path.rows])
            if legal:
                arms.add(contacts[0])
            yield 'visit'
            if legal:
                yield 'physical visit'
        if (path.direction[p] == 1 and len(below) > 1
                and (p < min(below) or p > max(below))):
            assert arms == {p, p+1}
            yield 'both arms'


def check_stopping_points(path):
    """Follow all exterior descents, even on examples with several choices."""
    leaves = {x for x in path.charge if not path.desc[x]}
    low, high = min(leaves), max(leaves)
    outside = {k for k in path.charge if k < low or high < k}
    for p in sorted(outside):
        clear = any(all(not path.crossing(k, x)
                        for k in path.charge if low <= k <= high)
                    for x in (p, p+1))
        if not clear or children(path, p) & outside:
            continue
        assert all(path.direction[k] == -1 for k in children(path, p))
        for k in children(path, p) - leaves:
            for child in children(path, k):
                assert path.direction[child] == 1
                assert any(all(not path.crossing(h, x)
                               for i, j in combinations(sorted(leaves), 2)
                               if child < i or j < child
                               for h in path.charge if i <= h <= j)
                           for x in (child, child+1))
        yield p


def replay():
    choices, counts, extra = Counter(), Counter(), []
    for label, sign, rows in SAMPLES:
        path = Path(rows, sign)
        path.check_core()
        assert list(check_stopping_points(path))
        counts.update(visits(path))
        leaves = [x for x in path.charge if not path.desc[x]]
        for i, j in combinations(leaves, 2):
            short, inside, full = interior(path, i, j)
            counts["pairs"] += 1
            counts["active interiors"] += int(inside)
            if i == 0 or j == path.n-2 or (i-j) % 2:
                continue
            new = [row[:i+1] + row[j+1:] for row in path.rows]
            if not physical(new):
                continue
            choices[full, inside] += 1
            if inside:
                outer = Path(new, sign)
                outer.check_core()
                lift_interior(path, i, j, short, outer)
                if not full:
                    extra.append((label, i, j))
    assert choices == {(True, True): 109, (True, False): 5,
                       (False, True): 2, (False, False): 22}
    assert extra == [('separated cuts', 10, 26), ('two candidate partners', 26, 42)]
    print("Pairs, visits and arm checks", dict(counts))
    print("Full and interior cancellation", dict(choices))
    print("Additional substitutions", extra)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
