"""Weighted optimization and independent finite tests for vertical-span.tex."""
from functools import lru_cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run this checker with assertions enabled.")


def schedule(m, marked, q, cells, sections):
    """Return minimum cost and a set of missing section indices, using backpointers."""
    assert m >= 1 and q >= 1 and set(marked) <= set(range(1, m + 1))
    assert len(cells) == m and len(sections) == m - 1
    assert all(x >= 0 for x in [*cells, *sections])
    costs = {(False, False, 0): 0}
    history = []
    for i in range(1, m + 1):
        new, pred = {}, {}
        for state, fee in costs.items():
            prev, odd, used = state
            for z in (False, True):
                if z and i == m:
                    continue
                lost = prev or z
                busy = prev or i in marked
                step = (z, odd if z else busy and not odd,
                        used + int(not z and busy and not odd))
                if step[2] > q:
                    continue
                new_fee = fee + (cells[i - 1] if lost else 0) + (sections[i - 1] if z else 0)
                if step not in new or new_fee < new[step]:
                    new[step] = new_fee
                    pred[step] = state
        history.append(pred)
        costs = new
    state = min(costs, key=costs.get)
    answer = costs[state]
    removed = set()
    for i in range(m, 0, -1):
        if state[0]:
            removed.add(i)
        state = history[i - 1][state]
    assert state == (False, False, 0)
    return answer, removed


def chambers(m, removed):
    """Position i is the edge from i-1 to i. Each pair (a,b) denotes (a,b]."""
    breaks = [0] + [i for i in range(1, m) if i not in removed] + [m]
    return list(zip(breaks, breaks[1:]))


def cuts(m, removed, marked):
    """Mark each required deletion of a cycle link by the index of its tail.

    Link zero joins the closing path to the first chamber. Link j>0
    leaves chamber j towards chamber j+1 or the closing path.
    """
    result = set()
    odd = False
    for j, (a, b) in enumerate(chambers(m, removed), 1):
        busy = b - a > 1 or b in marked
        odd = busy and not odd
        if odd:
            result.add(j)
    return result or {0}


def powerset(n):
    pool = range(1, n + 1)
    for size in range(n + 1):
        for selected in combinations(pool, size):
            yield set(selected)


@lru_cache(None)
def link_minimum(bits):
    """Test every cut set directly, including links at both ends."""
    r = len(bits)
    for size in range(1, r + 2):
        for subset in combinations(range(r + 1), size):
            if all(not x or i in subset or i + 1 in subset for i, x in enumerate(bits)):
                return size
    raise AssertionError("All links can be cut.")


def span_cost(marked):
    width = max(marked) - min(marked) + 1 if marked else 0
    return max(0, width - 2), (width - 1 if width >= 3 else 0)


def brute(m, marked, costs):
    """By direct partitions, independent of the recurrence and its state."""
    optimum = {}
    for removed in powerset(m - 1):
        parts = chambers(m, removed)
        busy = tuple(b - a > 1 or any(i in marked for i in range(a + 1, b + 1))
                     for a, b in parts)
        price = link_minimum(busy)
        assert len(cuts(m, removed, marked)) == price
        lost = {i for a, b in parts if b - a > 1 for i in range(a + 1, b + 1)}
        for j, (c, w) in enumerate(costs):
            fee = sum(c[i - 1] for i in lost) + sum(w[i - 1] for i in removed)
            for q in range(price, m + 1):
                index = j, q
                if index not in optimum or fee < optimum[index]:
                    optimum[index] = fee
    return optimum


def scan_check():
    count = 0
    for m in range(1, 9):
        standard = [([0] * m, [1] * (m - 1)), ([1] * m, [0] * (m - 1))]
        for marked in powerset(m):
            a = [((7 * i + len(marked)) % 13) for i in range(1, m + 1)]
            b = [(i * i + sum(marked)) % 11 for i in range(1, m)]
            prices = standard + [(a, b)]
            target = brute(m, marked, prices)
            assert (target[(0, 1)], target[(1, 1)]) == span_cost(marked)
            for (j, q), want in sorted(target.items()):
                c, w = prices[j]
                got, removed = schedule(m, marked, q, c, w)
                assert got == want
                assert len(cuts(m, removed, marked)) <= q
                assert got == (sum(c[i - 1] for i in range(1, m + 1)
                                   if i in removed or i - 1 in removed) +
                               sum(w[j - 1] for j in removed))
                count += 1
    print("Independent weighted comparisons", count)


def pattern(k):
    return {15 * j + i for j in range(k) for i in (1, 3, 4, 6, 8, 10, 12)}


def pareto(k, t):
    """Witness with 4k+t missing sections and 7k-t lost cells."""
    assert 0 <= t <= k
    marked = pattern(k)
    m = 15 * k - 3
    removed = set()
    for j in range(k):
        ranges = [(1, 1), (3, 4), (6, 12)] if j < t else [(1, 4), (6, 8), (10, 12)]
        for a, b in ranges:
            removed.update(range(15 * j + a + 1, 15 * j + b))
    lost = removed | {i + 1 for i in removed}
    assert len(removed) == 4 * k + t and len(lost) == 7 * k - t
    assert len(cuts(m, removed, marked)) == 3 * k
    return removed


def repeated_check():
    count = 0
    for k in [1, 2, 3, 4, 8, 13, 30]:
        m = 15 * k - 3
        for a, b in [(1, 0), (0, 1), (1, 1), (3, 2), (2, 3)]:
            fee, _ = schedule(m, pattern(k), 3 * k, [a] * m, [b] * (m - 1))
            assert fee == k * min(7 * a + 4 * b, 6 * a + 5 * b)
        for t in range(k + 1):
            pareto(k, t)
            count += 1
    print("Nondominated witnesses", count)


if __name__ == "__main__":
    scan_check()
    repeated_check()
