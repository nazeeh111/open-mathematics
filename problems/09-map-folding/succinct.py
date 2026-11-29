"""Read-only rank-code verification and enumeration for static 3-by-n maps."""
import argparse
from typing import NamedTuple


class Code(NamedTuple):
    first: int
    last: int
    middle: tuple[str, str]
    rows: str
    outer: str


def status(word, rank):
    return 1 if word[rank] == '1' else -1


def mate(event, start, size):
    """Find the matching bracket of one event with a counter and a scan."""
    opening = event(start)
    if opening == 0:
        return None
    debt = 1
    step = opening
    rank = start + step
    while 0 <= rank < size:
        debt += opening * event(rank)
        if debt == 0:
            return rank
        rank += step
    return None


def balanced(event, size):
    depth = 0
    for rank in range(size):
        depth += event(rank)
        if depth < 0:
            return False
    return depth == 0


def lower_is_first(n, labels, row, col, transverse):
    if row == 2:
        index = 2 * (2*n - 1) + col
    else:
        index = row * (2*n - 1) + 2*col
        index += transverse and col != n - 1
    return int(labels[index]) == (row + col) % 2


def middle_event(n, code, side, rank):
    if n == 1 or (rank == code.first and side == 1):
        return 0
    if rank == code.last and side != (n - 2) % 2:
        return 0
    return status(code.middle[side], rank)


def middle_path(n, code):
    rank = code.first
    for col in range(n):
        yield rank
        if col + 1 < n:
            rank = mate(lambda i: middle_event(n, code, col % 2, i), rank, n)
            if rank is None:
                return


def row_rank(rows, position):
    return sum(rows[i] == rows[position] for i in range(position))


def layer_rank(rows, row, ordinal):
    for rank, layer in enumerate(rows):
        if layer == row:
            if ordinal == 0:
                return rank
            ordinal -= 1
    raise ValueError('rank is outside the row')


def transverse_event(n, labels, code, side, rank):
    row = code.rows[rank]
    if row == '1':
        wanted = row_rank(code.rows, rank)
        for col, ordinal in enumerate(middle_path(n, code)):
            if ordinal == wanted:
                first = lower_is_first(n, labels, side, col, True)
                middle_opens = first if side == 1 else not first
                return 1 if middle_opens else -1
        raise ValueError('missing middle-row rank')
    if row == ('0' if side == 0 else '2'):
        ordinal = sum(code.rows[i] != '1' for i in range(rank))
        return status(code.outer, ordinal)
    return 0


def cell_rank(n, labels, code, row, col):
    path = middle_path(n, code)
    for _ in range(col):
        next(path)
    rank = layer_rank(code.rows, '1', next(path))
    if row == 1:
        return rank
    side = 0 if row == 0 else 1
    return mate(lambda i: transverse_event(n, labels, code, side, i), rank, 3*n)


def input_valid(n, labels):
    return n >= 1 and len(labels) == 5*n - 3 and all(bit in '01' for bit in labels)


def verify(n, labels, code):
    """Recognize codes for valid layer orders using read-only rescans."""
    if not input_valid(n, labels):
        return False
    if not (0 <= code.first < n and 0 <= code.last < n):
        return False
    if len(code.rows) != 3*n or any(code.rows.count(row) != n for row in '012'):
        return False
    if len(code.middle) != 2 or any(
        len(word) != n or any(bit not in '01' for bit in word) for word in code.middle
    ):
        return False
    if len(code.outer) != 2*n or any(bit not in '01' for bit in code.outer):
        return False

    for side in range(2):
        if not balanced(lambda i: middle_event(n, code, side, i), n):
            return False
    for rank in range(n):
        if sum(visited == rank for visited in middle_path(n, code)) != 1:
            return False
    for rank in middle_path(n, code):
        last = rank
    if last != code.last:
        return False

    for side in range(2):
        def event(rank):
            return transverse_event(n, labels, code, side, rank)
        if not balanced(event, 3*n):
            return False
        outer_row = '0' if side == 0 else '2'
        for rank, row in enumerate(code.rows):
            if row == '1':
                other = mate(event, rank, 3*n)
                if other is None or code.rows[other] != outer_row:
                    return False

    # Transverse hinges were checked by the bracket first/last and mate tests.
    # Check every horizontal direction and every same-page horizontal pair.
    for row in range(3):
        for col in range(n - 1):
            a = cell_rank(n, labels, code, row, col)
            b = cell_rank(n, labels, code, row, col + 1)
            if (a < b) != lower_is_first(n, labels, row, col, False):
                return False
            left, right = min(a, b), max(a, b)
            for other_row in range(row + 1):
                stop = col if other_row == row else n - 1
                for other_col in range(col % 2, stop, 2):
                    c = cell_rank(n, labels, code, other_row, other_col)
                    d = cell_rank(n, labels, code, other_row, other_col + 1)
                    low, high = min(c, d), max(c, d)
                    if left < low < right < high or low < left < high < right:
                        return False
    return True


def encode(n, order):
    """Materialize the code of a supplied full layer order for testing."""
    order = tuple(order)
    if n < 1 or sorted(order) != list(range(3*n)):
        raise ValueError('expected a full layer order')
    rank = {cell: i for i, cell in enumerate(order)}
    mids = [cell for cell in order if n <= cell < 2*n]
    middle_rank = {cell: i for i, cell in enumerate(mids)}
    words = [['0'] * n for _ in range(2)]
    for col in range(n - 1):
        a, b = n + col, n + col + 1
        words[col % 2][middle_rank[a]] = str(int(rank[a] < rank[b]))
        words[col % 2][middle_rank[b]] = str(int(rank[b] < rank[a]))
    return Code(
        middle_rank[n],
        middle_rank[2*n - 1],
        (''.join(words[0]), ''.join(words[1])),
        ''.join(str(cell // n) for cell in order),
        ''.join(str(int(rank[cell] < rank[n + cell % n]))
                for cell in order if cell // n != 1),
    )


def advance(digits, base):
    """Advance a writable word in place, returning False at overflow."""
    for index in range(len(digits) - 1, -1, -1):
        value = int(digits[index]) + 1
        if value < base:
            digits[index] = str(value)
            return True
        digits[index] = '0'
    return False


def codes(n):
    if n < 1:
        raise ValueError('expected n >= 1')
    rows = ['0'] * (3*n)
    statuses = ['0'] * (4*n)
    while True:
        row_word = ''.join(rows)
        if all(row_word.count(row) == n for row in '012'):
            for first in range(n):
                for last in range(n):
                    while True:
                        yield Code(first, last, (''.join(statuses[:n]), ''.join(statuses[n:2*n])),
                                   row_word, ''.join(statuses[2*n:]))
                        if not advance(statuses, 2):
                            break
        if not advance(rows, 3):
            return


def solve(n, labels):
    """Return an accepted code, if any, without retaining earlier codes."""
    if not input_valid(n, labels):
        raise ValueError('expected 5n-3 binary labels and n >= 1')
    return next((code for code in codes(n) if verify(n, labels, code)), None)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('labels')
    parser.add_argument('order', nargs='*', type=int, help='verify this layer order via its code')
    args = parser.parse_args()
    try:
        if args.order:
            code = encode(args.n, args.order)
            valid = verify(args.n, args.labels, code) and all(
                cell_rank(args.n, args.labels, code, *divmod(cell, args.n)) == rank
                for rank, cell in enumerate(args.order)
            )
            print('valid' if valid else 'invalid')
        else:
            code = solve(args.n, args.labels)
            print(code if code is not None else 'infeasible')
    except ValueError as exc:
        parser.error(str(exc))
