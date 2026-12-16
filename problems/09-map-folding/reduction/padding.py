"""Power padding and compact test input for long_replay.cpp.

Read signed triples on stdin. The default prints the exact sizes and
checks the overlap inequality using integer arithmetic. --stream writes
a seed and a repetition count for the linear-time C++ replay instead.
The orders and bits in the seed describe a run of three passes. The
expanded map is an ordinary, explicit instance of the decision problem.
"""

import argparse
import json
import sys

from promises import Construction, check_overlap, finite_window, replay
from reduce_map import Formula, Map


def padding(formula, k):
    if type(k) != int or k < 2:
        raise ValueError('the exponent k must be an integer at least two')
    base = Construction(formula, 1)
    grid = Map(base.strip)
    width = 28 + 30 * len(base.strip.tests)
    outside = grid.n - width
    # Least positive odd d with outside**k <= outside + d*width.
    gap = max(1, (outside**k - outside + width - 1) // width) | 1
    n = outside + gap * width
    first = grid.bases[formula.z]
    check_overlap(n, first, first + gap * width, k)
    if gap != 1 and outside**k <= n - 2 * width:
        raise ValueError('incorrect padding calculation')
    return dict(k=k, passes=gap + base.strip.size - 1, gap=gap, pass_width=width,
                n=n, outside=outside, overlap=gap * width)


def stream(formula, plan, forced):
    case = Construction(formula, 3, forced)
    seed = case.certificates()
    hits = replay(seed)
    first, end = seed['overlap']
    assert hits == 2 * case.strip.size
    assert end - first == 3 * plan['pass_width']
    assert first + seed['n'] - end == plan['outside']
    print(seed['n'], first, end, seed['cut'], *seed['exceptional'],
          plan['k'], plan['gap'], plan['n'], plan['passes'])
    print(seed['labels'])
    for name in ('order', 'alternate', 'prefix', 'suffix'):
        print(len(seed[name]), *seed[name])


def main():
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--power', type=int, default=2)
    parser.add_argument('--stream', action='store_true')
    parser.add_argument('--force', type=json.loads, default=[], help='names required to be true')
    args = parser.parse_args()
    formula = Formula(json.load(sys.stdin))
    if not isinstance(args.force, list) or any(type(v) is not int or v not in formula.base for v in args.force):
        parser.error('expected a list of variable names from the formula')
    plan = padding(formula, args.power)
    if args.stream:
        finite_window()
        stream(formula, plan, args.force)
    else:
        print(json.dumps(plan, sort_keys=True))


if __name__ == '__main__':
    main()
