"""Test the staged learner and the lower-bound calculation separately."""
from fractions import Fraction
from itertools import combinations
from math import comb
from random import Random
import json

from by_rank import Limits, predict
from batch import batch, observe
from prefix import conditional_from_queries, examples, queries, search
from sampling import check, positions


def stages():
    """Membership-only run and an independent stream of uniform examples."""
    f = lambda x: any(x & e == e for e in (11, 12, 17, 39))
    limits = Limits(6, 1, Fraction(1, 8))
    tables, _ = observe(batch(6, 0, 0, direct=True), f)
    view = conditional_from_queries(tables)
    influence, _ = view(0, 0)
    after, _ = view(1, 1)
    scores = [int(32*influence(1 << i)) for i in range(6)]
    residual = [int(16*after(1 << i)) for i in range(6)]
    check(scores == [15, 3, 11, 13, 9, 1] and residual.index(max(residual)) == 4,
          'conditional rank order')
    short, baseline = search(limits, 2, view, longest=1)
    check(short is None, 'single tests should exhaust the budget')
    tree, info = queries(6, 1, 2, Fraction(1, 8), Fraction(1, 16), f)
    check(info['largest_batch'] == 2, 'second length was unnecessary')
    rng = Random(23)
    calls = 0

    def sample():
        nonlocal calls
        calls += 1
        check(calls <= 16896, 'early sample should pass validation')
        x = rng.getrandbits(6)
        return x, f(x)

    h, report = examples(6, 1, 2, limits.eps, Fraction(1, 16), sample, trial_size=16384)
    for t in (tree, h):
        check(all(predict(t, x) == f(x) for x in range(64)), 'incorrect tree')
    check(report['mode'] == 'validated' and calls == 16896, 'sample use')
    return dict(scores_over_32=scores, after_a_over_16=residual, one_at_a_time=baseline,
                membership=info, output=tree, uniform=report, sample_tree=h)


def obstruction(t):
    """Influences at the root and face counts. Does not run the large search."""
    r = 2*t+2
    m = comb(2*t, t)
    n = 2*r-1 + 3 + 2 + 2*t + m
    depth = 3*(r+7)
    atom = Fraction(1, 1 << (2*r-1))
    # A random selector is balanced. At the exceptional word W OR S is 7/8.
    control = (Fraction(1, 2)-atom/8)/4
    data = atom*Fraction(7, 32)/(1 << (2*t))
    edge = Fraction(comb(2*r-2, r-1), 1 << (2*r-2))
    main_upper = (edge+2*atom)*Fraction(7, 8)
    main_lower = (edge-2*atom)*Fraction(7, 8)
    gap = Fraction(1, 32*r)
    check(control > main_upper+atom and main_lower > atom+gap, 'first ranking')
    check(Fraction(m-1, 4 << (2*t)) >= gap, 'second ranking')
    alpha = Fraction(1, 512 << depth)
    check(Fraction(1, 1 << (3*r+1)) > 3*alpha and data > 3*alpha, 'mass test')
    count = (1 << (r-1))*comb(m, r-1)
    return dict(t=t, rank=r, bits=n, addresses=m, first=str(control), data=str(data),
                main_high=str(main_upper), main_low=str(main_lower), depth=depth,
                distinct_last_faces=count, budget=3*r+2)


def short_witnesses():
    """Enumerate the pins in the proof for t=2, with a specified first D pin."""
    t, r = 2, 6
    low = (1 << (2*r-1))-1
    d = 7 << (2*r-1)
    w = 3 << (2*r+2)
    address = ((1 << (2*t))-1) << (2*r+4)
    y = ((1 << comb(2*t, t))-1) << (2*r+4+2*t)
    full = low | d | w | address | y
    first = d & -d
    z = (1 << r)-1
    groups = sorted(a+b for a, b in combinations(positions(address), 2))
    choices = dict(zip(groups, positions(y)))

    def f(x):
        a = x & address
        sel = a.bit_count() > t or bool(x & choices.get(a, 0))
        return bool(x & d and (x & low).bit_count() >= r and
                    (x & low & ~z or x & w or sel))

    visited = set()
    labels, tests = set(), 0
    for j in range(r):
        for group in combinations(positions(y), j):
            mask = first | sum(group)
            for word in range(1 << j):
                ones = sum(i for k, i in enumerate(group) if word >> k & 1)
                if j == r-1:
                    visited.add((mask, ones))
                    # A signature of the named residual, exposing free data twice.
                    labels.add(tuple(f(z | (d ^ first) | a | ones | v)
                                     for a in groups for v in (0, y ^ sum(group))))
                budget = r-1-j
                more = [(0, 0)]
                if budget:
                    more.extend((i, b*i) for i in positions(full ^ mask) for b in (0, 1))
                for i, a in more:
                    rest = budget-int(i != 0)
                    available = full ^ (mask | i)
                    chosen = ones | a
                    pins = 0
                    for block in (d, w):
                        candidates = available & block
                        check(candidates, 'cannot force a control')
                        pins |= candidates & -candidates
                    check(((mask | i) & low).bit_count()+rest < r, 'too many majority pins')
                    check(not f(chosen | pins) and f(chosen | pins | (available & low)),
                          'opposite completions')
                    tests += 1
    check(len(visited) == len(labels) == (1 << (r-1))*comb(6, r-1),
          'face collisions')
    return dict(last=len(visited), signatures=len(labels), checked=tests)


if __name__ == '__main__':
    print(json.dumps(dict(small=stages(), prefixes=short_witnesses(),
                          bounds=[obstruction(i) for i in (8, 12, 32)]),
                     separators=(',', ':'), sort_keys=True))
