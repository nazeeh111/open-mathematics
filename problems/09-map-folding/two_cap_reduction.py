"""Construct two-cap folds by inserting adjacent equal middle arrows."""

import argparse
from itertools import product

from closure import close, maekawa, problem
from longitudinal_code import valid_order
from orientation_profiles import encode, universal_order


# Width-four layer orders from bottom to top, with row-major face IDs.
TWO_COLUMN_BASE = {
    (0, 0, 0): (1, 11, 7, 3, 2, 6, 5, 9, 8, 4, 10, 0),
    (0, 0, 1): (1, 2, 6, 5, 9, 8, 4, 10, 11, 7, 3, 0),
    (0, 1, 1): (2, 1, 5, 6, 10, 11, 7, 9, 8, 4, 0, 3),
    (1, 0, 0): (11, 8, 4, 0, 1, 7, 3, 2, 6, 5, 9, 10),
    (1, 1, 0): (8, 11, 7, 3, 2, 4, 0, 1, 5, 6, 10, 9),
    (1, 1, 1): (2, 8, 4, 0, 1, 5, 6, 10, 11, 7, 9, 3),
}


def winding(middle):
    return sum((-1)**i * (2 * bit - 1) for i, bit in enumerate(middle[1:-1]))


def labels(middle):
    return encode((0,) + (1,) * (len(middle) - 1) + (0,), middle)


def construct(middle):
    """Return the guaranteed stack, or None outside the sufficient condition."""
    middle = tuple(middle)
    if len(middle) < 2 or any(bit not in (0, 1) for bit in middle):
        raise ValueError("expected at least two binary middle-row arrows")
    interior = middle[1:-1]
    # Column groups are ordered left to right. A node (bit, a, b, c)
    # records three groups that replaced a single cell in each row.
    reduced = []
    groups = [1]
    for col, bit in enumerate(interior, start=2):
        if reduced and reduced[-1] == bit:
            reduced.pop()
            right = groups.pop()
            left = groups.pop()
            groups.append((bit, left, right, col))
        else:
            reduced.append(bit)
            groups.append(col)
    base = (middle[0], *reduced, middle[-1])
    if len(reduced) == 0:
        order = universal_order(3, labels(base))
    elif len(reduced) == 1 and base in TWO_COLUMN_BASE:
        order = TWO_COLUMN_BASE[base]
    else:
        return None

    width = len(middle) + 1
    columns = [0, *groups, width - 1]
    expanded = []
    for face in order:
        row, col = divmod(face, len(columns))
        stack = [columns[col]]
        while stack:
            node = stack.pop()
            if isinstance(node, int):
                expanded.append(row * width + node)
            else:
                bit, left, center, right = node
                increasing = bit == (row == 1)
                stack.extend((right, center, left) if increasing else (left, center, right))
    return tuple(expanded)


def check_word(profile, middle, order):
    width = len(profile)
    bits = encode(profile, middle)
    assert maekawa(width, bits)
    assert sorted(order) == list(range(3 * width))
    assert valid_order(order, problem(width, bits)[0])


def check_erasure_counterexample():
    # Both transverse seams at each column share this orientation.
    profile = (0, 1, 0, 0, 1, 0)
    middle = (1, 1, 1, 0, 1)
    column = 3
    big_profile = profile[:column] + (profile[column],) * 3 + profile[column + 1:]
    big_middle = middle[:column] + (0, 0) + middle[column:]
    short = encode(profile, middle)
    long = encode(big_profile, big_middle)
    assert short == "011111000001000101111101100"
    assert long == "0111111001000001000101100111110111000"
    long_order = (19, 16, 8, 20, 0, 1, 6, 14, 22, 23, 15, 7, 21, 9, 17, 18,
                  10, 13, 12, 11, 3, 4, 5, 2)
    check_word(big_profile, big_middle, long_order)
    assert maekawa(len(profile), short)
    assert close(len(profile), *problem(len(profile), short)) is None
    print("Width-eight witness and width-six contradiction verified.")


def check(max_run):
    for base in ((0, 1, 0), (1, 0, 1)):
        assert close(4, *problem(4, labels(base))) is None
    count = 0
    for length in range(1, max_run + 1):
        for middle in product((0, 1), repeat=length + 1):
            value = winding(middle)
            guaranteed = value == 0 if length % 2 else abs(value) == 1 and (
                (middle[0], middle[-1], value) not in ((0, 0, 1), (1, 1, -1))
            )
            order = construct(middle)
            assert (order is not None) == guaranteed
            if order is not None:
                check_word((0,) + (1,) * length + (0,), middle, order)
                count += 1
    print(f"Verified {count} constructed two-cap folds through run length {max_run}.")
    check_erasure_counterexample()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("middle", nargs="?", help="binary arrows of the middle row")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--max-run", type=int, default=9)
    args = parser.parse_args()
    if args.check and not args.middle:
        if args.max_run < 1:
            parser.error("--max-run must be positive")
        if not __debug__:
            parser.error("verification requires assertions")
        check(args.max_run)
    elif args.middle and not args.check and len(args.middle) >= 2 and set(args.middle) <= {"0", "1"}:
        order = construct(tuple(map(int, args.middle)))
        print("outside sufficient condition" if order is None else " ".join(map(str, order)))
    else:
        parser.error("provide a middle-row word or use --check")


if __name__ == "__main__":
    main()
