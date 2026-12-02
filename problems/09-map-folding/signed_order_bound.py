"""Certify a separating inequality on a hull of topological orders."""

from collections import defaultdict
from functools import cache

from closure import close


def verify_order_cut(width, arcs, pairs, weights, row_count, expected_minimum, expected_states):
    """Minimize a weighted sum of signed crossings on the closure's extensions."""
    reach = close(width, arcs, pairs)
    assert reach is not None
    cells = range(row_count * width)
    pairs = [pair for pair in pairs if all(v in cells for v in pair)]
    prior = [sum(1 << u for u in cells if (reach[u] >> v) & 1) for v in cells]
    # Appending v contributes x_uv = 1 for exactly the u already in the prefix.
    terms = [defaultdict(int) for _ in cells]
    for pair_id, weight in weights.items():
        a, b, c, d = pairs[int(pair_id)]
        terms[c][a] += weight
        terms[c][b] -= weight
        terms[d][a] -= weight
        terms[d][b] += weight
    changes = [[(1 << u, w) for u, w in row.items() if w] for row in terms]
    full = (1 << len(cells)) - 1

    @cache
    def minimum(prefix):
        if prefix == full:
            return 0
        return min(
            sum(w for mask, w in changes[v] if mask & prefix) + minimum(prefix | (1 << v))
            for v in cells if not (prefix >> v) & 1 and not prior[v] & ~prefix
        )

    assert minimum(0) == expected_minimum > 0
    assert minimum.cache_info().currsize == expected_states
    print(f"Verified minimum signed sum {expected_minimum} over {expected_states} prefix sets.")
