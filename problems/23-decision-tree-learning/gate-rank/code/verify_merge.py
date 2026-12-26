"""Independent small checks for grouping, scans, and merging observed levels."""
from argparse import ArgumentParser
from functools import cache
from json import dumps
from math import comb

from count_classes import Group
from trees import demand


def project(levels, width, part):
    """Possible positive counts, and thresholds forced by negative counts."""
    p, n = set(), set()
    for u in range(part+1):
        for v in range(width-part+1):
            if u and u+v in levels:
                p.add(u)
            if u and width+1-u-v in levels:
                n.add(part+1-u)
    demand(p == n, 'dual projection')
    return tuple(sorted(p))


def scan(width, levels):
    """Propagate the number of histories at each count in a fixed order."""
    count = [1]
    stops = 0
    for used in range(width+1):
        next_row = [0]*(used+2)
        for weight, ways in enumerate(count):
            if not ways:
                continue
            if any(weight < t <= weight+width-used for t in levels):
                next_row[weight] += ways
                next_row[weight+1] += ways
            else:
                stops += ways
        count = next_row
    demand(not any(count), 'incomplete scan')
    return stops


@cache
def bounds(width, levels):
    part = Group((1 << width)-1, levels)
    # Count the histories by the first positions before a request,
    # with both counts given by their distances from an endpoint.
    ones = min(levels)-1
    zeros = width-max(levels)
    q = 1+sum(comb(width, t) + comb(width, width+1-t) for t in levels)
    w = sum(int(mask.bit_count() == ones) for mask in range(1 << (ones+zeros)))
    demand((part.reserve, part.price) == (w, q), 'group parameters')
    return w, q


def check(width):
    tests = first = second = 0
    largest = 1
    for code in range(1, 1 << width):
        levels = tuple(t+1 for t in range(width) if code >> t & 1)
        w, q = bounds(width, levels)
        # Scanning gives the exact category, including adjacent levels.
        actual = scan(width, levels)
        demand(len(levels)+1 <= actual <= q, 'physical leaves')
        largest = max(largest, actual)
        for left in range(1, width):
            right = width-left
            a, b = bounds(left, project(levels, width, left))
            c, d = bounds(right, project(levels, width, right))
            demand(w >= a*c and q <= b*d, 'merge')
            first += int(w > a*c)
            second += int(q < b*d)
            tests += 1
    return dict(width=width, profiles=(1 << width)-1, splits=tests, max_leaves=largest,
                strict_reserve=first, strict_price=second)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--start', type=int, default=1)
    parser.add_argument('--through', type=int, default=12)
    opt = parser.parse_args()
    for size in range(opt.start, opt.through+1):
        print(dumps(check(size), sort_keys=True), flush=True)
