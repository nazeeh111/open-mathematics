"""Exact static 3-by-n map folding by depth-first column insertion."""
import argparse
from itertools import combinations, permutations

from closure import maekawa, problem


def extensions(order, column):
    """Insert three distinct cells, preserving the order of all old cells."""
    for slots in combinations(range(len(order) + 3), 3):
        for cells in permutations(column):
            layers = iter(order)
            inserted = dict(zip(slots, cells))
            yield tuple(
                inserted[i] if i in inserted else next(layers)
                for i in range(len(order) + 3)
            )


def valid_order(order, incident):
    """A directed hinge opens at its lower face and closes at its upper face."""
    stacks = [[] for _ in range(4)]
    for cell in order:
        for side, other, opens in incident[cell]:
            stack = stacks[side]
            if opens:
                stack.append(other)
            elif not stack or stack.pop() != cell:
                return False
    return not any(stacks)


def prefix_orders(n, bits):
    """Yield every witness, with cells numbered in row-major order from zero."""
    arcs, _ = problem(n, bits)
    if not maekawa(n, bits):
        return

    # materialize only the hinge incidence of each physical column prefix
    incident = [{} for _ in range(n)]
    for lower, upper, side in arcs:
        first_prefix = max(lower % n, upper % n)
        for col in range(first_prefix, n):
            incident[col].setdefault(lower, []).append((side, upper, True))
            incident[col].setdefault(upper, []).append((side, lower, False))

    def extend(order, col):
        return extensions(order, (col, n + col, 2*n + col))

    # Each iterator holds just one prefix and polynomial-size local state.
    pending = [extend((), 0)]
    while pending:
        col = len(pending) - 1
        candidate = next(pending[-1], None)
        if candidate is None:
            pending.pop()
        elif valid_order(candidate, incident[col]):
            if col == n - 1:
                yield candidate
            else:
                pending.append(extend(candidate, col + 1))


def solve(n, bits):
    """Return the first valid order, or None if the given assignment is infeasible."""
    return next(prefix_orders(n, bits), None)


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
