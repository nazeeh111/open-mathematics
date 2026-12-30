"""Enumerate the comparisons that exchange on one entire level."""
from collections import Counter
from itertools import combinations
from functools import lru_cache

from observations import columns, levels, step
from decomposition import Layout, packings, solve


def classify(n, d, k):
    bits = columns(n)
    masks = levels(bits)
    full = masks[k]
    domain = masks[0] | full | masks[n]
    first = tuple((i, i + 1) for i in range(0, n - 1, 2))
    start = tuple(c & domain for c in bits)
    second = step(start, first)
    edges = tuple(combinations(range(n), 2))
    counts = Counter()
    lengths = Counter()
    first_answer = None

    @lru_cache(maxsize=10000)
    def next_rows(state, remaining):
        """In one last layer pair only errors. Otherwise try all active edges."""
        if remaining == 1:
            allowed = []
            for i, j in edges:
                errors_i, errors_j = state[i] & full, full & ~state[j]
                if i < k <= j and errors_i == errors_j and errors_i:
                    allowed.append((i, j))
        else:
            allowed = [e for e in edges if state[e[0]] & ~state[e[1]]]
        out = []
        for row in packings(allowed):
            nxt = step(state, row)
            if remaining == 1 and any(c & full if i < k else full & ~c
                                      for i, c in enumerate(nxt)):
                continue
            out.append(nxt)
        return tuple(out)

    def extend(history):
        nonlocal first_answer
        remaining = d + 1 - len(history)
        counts["visited"] += 1
        if remaining == 0:
            counts["sorted level"] += 1
            layout = Layout(n, (0, k, n), history)
            assert layout.forced[0] == first
            lengths[sum(map(len, layout.forced))] += 1
            completion = solve(layout, counts)
            if completion is not None:
                counts["extendible"] += 1
                if first_answer is None:
                    first_answer = completion
            return
        for nxt in next_rows(history[-1], remaining):
            extend(history + (nxt,))
    assert d >= 2 and 1 <= k < n
    extend((start, second))
    next_rows.cache_clear()
    return dict(counts), dict(sorted(lengths.items())), first_answer
