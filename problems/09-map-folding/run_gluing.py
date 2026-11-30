"""Check succinct gluing of two three-row stacks at a column cut."""

import argparse
from dataclasses import dataclass
from functools import cache
from itertools import combinations, groupby, product

from strip_join import hinges, orders


@dataclass(frozen=True)
class Summary:
    pieces_per_run: tuple[int, ...]
    boundary: tuple[int, ...]
    pages: tuple[str, ...]


def encode_pairs(count, pairs):
    """Encode distinct noncrossing pairs on ordered indices."""
    starts = [0] * count
    ends = [0] * count
    for first, last in pairs:
        starts[first] += 1
        ends[last] += 1
    return "|".join(")" * end + "(" * start for start, end in zip(starts, ends))


@cache
def decode_pairs(code):
    opened = []
    pairs = set()
    for piece, marks in enumerate(code.split("|")):
        for mark in marks:
            if mark == ")":
                first = opened.pop()
                assert first < piece
                pairs.add((first, piece))
            else:
                assert mark == "("
                opened.append(piece)
    assert not opened
    return frozenset(pairs)


def summarize(order, lengths, boundary, edges):
    pieces = []
    pieces_per_run = []
    boundary_set = set(boundary)
    cursor = 0
    for length in lengths:
        first_piece = len(pieces)
        pending = []
        for cell in order[cursor:cursor + length]:
            if cell in boundary_set:
                if pending:
                    pieces.append(pending)
                    pending = []
                pieces.append([cell])
            else:
                pending.append(cell)
        if pending:
            pieces.append(pending)
        pieces_per_run.append(len(pieces) - first_piece)
        cursor += length
    assert cursor == len(order)
    assert len(pieces) <= len(lengths) + 2 * len(boundary)

    piece_of = {cell: index for index, piece in enumerate(pieces) for cell in piece}
    pages = [set() for _ in range(4)]
    for a, b, side in edges:
        first, last = sorted((piece_of[a], piece_of[b]))
        if first != last:
            pages[side].add((first, last))
    codes = tuple(encode_pairs(len(pieces), pairs) for pairs in pages)
    for code, pairs in zip(codes, pages):
        assert decode_pairs(code) == pairs
        # A simple noncrossing graph on the refined indices is outerplanar.
        assert len(pairs) <= max(0, 2 * len(pieces) - 3)
    return Summary(tuple(pieces_per_run), tuple(piece_of[cell] for cell in boundary), codes)


def piece_positions(summaries, ownership):
    counts = [iter(summary.pieces_per_run) for summary in summaries]
    positions = [[], []]
    cursor = 0
    for owner in ownership:
        amount = next(counts[owner])
        positions[owner].extend(range(cursor, cursor + amount))
        cursor += amount
    return positions


def alternates(first, second):
    a, b = first
    c, d = second
    return a < c < b < d or c < a < d < b


def combine(left, right, ownership, seam_page):
    """Return seam directions and mixed conflicts using summaries only."""
    summaries = left, right
    positions = piece_positions(summaries, ownership)
    private = [
        [
            [(ranks[a], ranks[b]) for a, b in decode_pairs(page)]
            for page in summary.pages
        ]
        for summary, ranks in zip(summaries, positions)
    ]
    endpoints = [
        [ranks[piece] for piece in summary.boundary]
        for summary, ranks in zip(summaries, positions)
    ]
    directions = tuple(a < b for a, b in zip(*endpoints))
    seam = [tuple(sorted(pair)) for pair in zip(*endpoints)]

    private_crossing = any(
        alternates(a, b)
        for page in range(4)
        for a in private[0][page]
        for b in private[1][page]
    )
    seam_private_crossing = any(
        alternates(a, b)
        for a in seam
        for half in private
        for b in half[seam_page]
    )
    seam_crossing = any(alternates(a, b) for a, b in combinations(seam, 2))
    return directions, (private_crossing, seam_private_crossing, seam_crossing)


def direct_valid(order, incident):
    """Independent four-stack verification on actual cell endpoints."""
    pending = [[] for _ in range(4)]
    seen = set()
    for cell in order:
        for other, side in incident[cell]:
            if other in seen:
                if pending[side].pop() != cell:
                    return False
            else:
                pending[side].append(other)
        seen.add(cell)
    return True


def shuffles(left_size, right_size, max_runs):
    for left_positions in combinations(range(left_size + right_size), left_size):
        left = set(left_positions)
        groups = tuple(
            (owner, sum(1 for _ in run))
            for owner, run in groupby(int(i not in left) for i in range(left_size + right_size))
        )
        lengths = tuple(tuple(n for who, n in groups if who == side) for side in range(2))
        if max(map(len, lengths)) <= max_runs:
            yield tuple(who for who, _ in groups), lengths


def embed(strips, width, local_width, offset):
    for strip in strips:
        yield tuple((cell // local_width) * width + offset + cell % local_width for cell in strip)


def census(width, cut, max_runs):
    edges = list(hinges(3, width))
    bounds = tuple(tuple(row * width + col for row in range(3)) for col in (cut - 1, cut))
    left_edges = [(a, b, p) for a, b, p in edges if a % width < cut and b % width < cut]
    right_edges = [(a, b, p) for a, b, p in edges if a % width >= cut and b % width >= cut]
    incident = [[] for _ in range(3 * width)]
    for a, b, side in edges:
        incident[a].append((b, side))
        incident[b].append((a, side))

    strips = (
        list(embed(orders(3, cut), width, cut, 0)),
        list(embed(orders(3, width - cut), width, width - cut, cut)),
    )

    @cache
    def summary(side, order, lengths):
        return summarize(order, lengths, bounds[side], (left_edges, right_edges)[side])

    feasible = infeasible = 0
    categories = [0, 0, 0]
    for ownership, lengths in shuffles(3 * cut, 3 * (width - cut), max_runs):
        for left, right in product(*strips):
            left_summary = summary(0, left, lengths[0])
            right_summary = summary(1, right, lengths[1])
            directions, conflicts = combine(left_summary, right_summary, ownership, (cut - 1) % 2)

            cursors = [0, 0]
            counts = [iter(side) for side in lengths]
            halves = left, right
            stack = []
            for owner in ownership:
                first = cursors[owner]
                cursors[owner] += next(counts[owner])
                stack.extend(halves[owner][first:cursors[owner]])
            ranks = {cell: index for index, cell in enumerate(stack)}
            assert directions == tuple(ranks[a] < ranks[b] for a, b in zip(*bounds))
            actual = direct_valid(stack, incident)
            assert actual == (not any(conflicts)), (width, cut, stack)
            if actual:
                feasible += 1
            else:
                infeasible += 1
            for index, flag in enumerate(conflicts):
                categories[index] += flag

    print(
        f"3 x {width}, cut {cut}: {feasible} valid, {infeasible} invalid; "
        f"private/private, seam/private, seam/seam conflicts {tuple(categories)}",
        flush=True,
    )
    return feasible, infeasible, categories


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("widths", nargs="*", type=int, default=[2, 3])
    parser.add_argument("--max-runs", type=int, default=4, help="maximum runs per half")
    parser.add_argument("--cut", type=int, help="check only this column cut for each width")
    args = parser.parse_args()
    if args.max_runs < 1 or any(width < 2 for width in args.widths):
        parser.error("widths must be at least two and max-runs must be positive")
    for width in args.widths:
        if args.cut is not None and not 1 <= args.cut < width:
            parser.error(f'cut must be between 1 and {width - 1} for width {width}')
        for cut in range(1, width) if args.cut is None else (args.cut,):
            census(width, cut, args.max_runs)


if __name__ == "__main__":
    main()
