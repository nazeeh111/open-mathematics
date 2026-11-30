"""Exact static 3-by-n map folding by paired strip-prefix search."""
import argparse
from collections import defaultdict

from closure import maekawa, problem
from cut_merge import merge
from prefix_solver import valid_order


def extensions(order, middle, outer):
    """Insert two cells and preserve the order of all old cells."""
    for middle_slot in range(len(order) + 1):
        with_middle = order[:middle_slot] + (middle,) + order[middle_slot:]
        for outer_slot in range(len(with_middle) + 1):
            yield with_middle[:outer_slot] + (outer,) + with_middle[outer_slot:]


def pair_orders(n, bits):
    """Yield every valid pair whose two middle-row subsequences agree."""
    arcs, _ = problem(n, bits)
    if not maekawa(n, bits):
        return

    incidence = [({}, {}) for _ in range(n)]
    for a, b, side in arcs:
        first_prefix = max(a % n, b % n)
        for strip in range(2):
            if not all(strip <= cell // n <= strip + 1 for cell in (a, b)):
                continue
            for col in range(first_prefix, n):
                incident = incidence[col][strip]
                incident.setdefault(a, []).append((side, b, True))
                incident.setdefault(b, []).append((side, a, False))

    def middle_order(order):
        return tuple(cell for cell in order if n <= cell < 2*n)

    def extend(upper, lower, col):
        middle = n + col
        top, bottom = incidence[col]
        lower_by_middle = defaultdict(list)
        for below in extensions(lower, middle, 2*n + col):
            if valid_order(below, bottom):
                lower_by_middle[middle_order(below)].append(below)
        for above in extensions(upper, middle, col):
            if valid_order(above, top):
                for below in lower_by_middle.get(middle_order(above), ()):
                    yield above, below

    pending = [extend((), (), 0)]
    while pending:
        col = len(pending) - 1
        candidate = next(pending[-1], None)
        if candidate is None:
            pending.pop()
        elif col == n - 1:
            yield candidate
        else:
            pending.append(extend(*candidate, col + 1))


def solve(n, bits):
    """Return a full valid stack or None if the assignment cannot fold."""
    for upper, lower in pair_orders(n, bits):
        order = merge(n, upper, lower)
        if order is not None:
            return order
    return None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, help='number of columns')
    parser.add_argument('bits', help='row-major hinge labels, 0 mountain and 1 valley')
    args = parser.parse_args()
    try:
        result = solve(args.n, args.bits)
    except ValueError as exc:
        parser.error(str(exc))
    if result is None:
        print('infeasible')
    else:
        print(' '.join(map(str, result)))
