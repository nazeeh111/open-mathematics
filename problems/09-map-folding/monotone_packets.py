"""Rank constructions for a run with fixed longitudinal directions."""

from itertools import permutations


def row_bands(directions):
    groups = [[0]]
    for row in (1, 2):
        if directions[row] == directions[row - 1]:
            groups[-1].append(row)
        else:
            groups.append([row])
    return groups


def homogeneous_order(n, directions, rungs):
    """Construct a complete order when no columns lie outside the run."""
    bands = row_bands(directions)
    stacks = []
    for band in bands:
        first = next(
            rows
            for rows in permutations(band)
            if all((rows.index(r) < rows.index(r + 1)) == rungs[r] for r in band[:-1])
        )
        cols = range(n) if directions[band[0]] else reversed(range(n))
        stacks.append(
            [r * n + c for c in cols for r in (first if c % 2 == 0 else first[::-1])]
        )
    for priority in permutations(range(len(bands))):
        if all(
            (priority.index(i) < priority.index(i + 1)) == rungs[bands[i][-1]]
            for i in range(len(bands) - 1)
        ):
            return tuple(v for i in priority for v in stacks[i])
    raise AssertionError("the band precedence graph is a path")


def lift_packets(reduction, order):
    """Insert an even number of columns inside a clean pair of packets."""
    n = reduction.width
    extra = reduction.original_width - n
    first = reduction.first + 1
    stop = reduction.first + reduction.length - extra - 1
    bands = row_bands(reduction.directions)
    rank = {v: i for i, v in enumerate(order)}
    for col in range(first, stop - 1, 2):
        gaps = []
        for band in bands:
            positions = [rank[row * n + c] for row in band for c in (col, col + 1)]
            if max(positions) - min(positions) + 1 != 2 * len(band):
                break
            gaps.append(min(positions) + len(band))
        else:
            insertion = {}
            for band, cut in zip(bands, gaps, strict=True):
                rows = sorted(band, key=lambda row: rank[row * n + col])
                steps = range(1, extra + 1)
                if not reduction.directions[band[0]]:
                    steps = reversed(steps)
                insertion[cut] = [
                    r * reduction.original_width + col + d
                    for d in steps
                    for r in (rows[::-1] if d % 2 else rows)
                ]
            lifted = []
            for i, v in enumerate(order):
                if i in insertion:
                    lifted.extend(insertion[i])
                r, c = divmod(v, n)
                lifted.append(
                    r * reduction.original_width + c + (extra if c > col else 0)
                )
            return tuple(lifted)
    raise ValueError("no clean adjacent packets in the supplied reduced order")
