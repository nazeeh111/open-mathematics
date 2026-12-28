"""Geometric replay and line-capacity checks for the width threshold.

Run with Python assertions enabled. The default audit needs only the three
width-threshold modules and the project's cyclic.py. Use --repository to
compare the original coordinate and sweep helpers as well. Use --profiles
to check the recognition formula against literal lists on small boards.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from dataclasses import replace
from math import gcd

from cyclic import Grid, normalized
from width_threshold import _profile, bounds, threshold, verify


def capacities(w, a, b):
    """Literal number of short sides after placing each feasible long count."""
    return tuple((w-j*b)//a for j in range(w//b+1))


def check(A, B, u, v, n, boxes):
    """Check orientation, count and separation without using the construction."""
    W, H, a, b, _ = normalized(A, B, u, v, 1)
    events = []
    count = 0
    for g in boxes:
        assert type(g) is Grid and all(type(x) is int for x in vars(g).values())
        assert (g.w, g.h) in ((a, b), (b, a))
        assert g.columns > 0 and g.rows > 0
        right, top = g.x+g.columns*g.w, g.y+g.rows*g.h
        assert 0 <= g.x < right <= W and 0 <= g.y < top <= H
        count += g.columns*g.rows
        events.append((g.x, 1, (g.y, top)))
        events.append((right, 0, (g.y, top)))
    assert count == n
    # At equal x, remove intervals before inserting new ones. An entering
    # interval need only be compared with its immediate neighbors.
    active = []
    for _, entering, interval in sorted(events):
        k = bisect_left(active, interval)
        if not entering:
            assert active.pop(k) == interval
            continue
        assert k == 0 or active[k-1][1] <= interval[0]
        assert k == len(active) or interval[1] <= active[k][0]
        active.insert(k, interval)
    assert not active


def _repository_origins(plan, boxes, point):
    """Compare each lifted origin with the existing repository formula."""
    model = replace(plan, short=plan.a, long=plan.b, transpose=False)
    params = plan.a, plan.short, plan.d, plan.long % plan.short
    grids = (model.grid_at(i) for i in range(model.slots))
    for g, out in zip(filter(None, grids), boxes, strict=True):
        xy = point(g.x, *params), point(g.y, *params)
        assert (out.x, out.y) == (xy[::-1] if plan.transpose else xy)


def audit(repository=False):
    if repository:
        from audit_turns import check as sweep
        from capacity_lift import point

    plans = grids = observations = lifted = 0
    for beta in range(2, 12):
        for s in range(1, 6):
            a = beta*s+1
            h = a-s
            Q = threshold(beta, s)
            for d in (h, 3*h+2, 100*a+7):
                b = d*a+1
                H = beta*b+(d+h)*a
                for q in (s-1, Q-a, Q, Q+a, Q+(2*a+1)*a):
                    W = q*b+1
                    n = W*H//(a*b)-int(q < Q)
                    rem = q+3
                    u = a*rem+1
                    v = d*u+rem
                    w = q*v+rem+(q+1)//a
                    t = (H//a)*u+beta*rem
                    for x, y, short, long in ((W, H, a, b), (w, t, u, v)):
                        assert capacities(W, a, b) == capacities(x, short, long)
                        assert capacities(H, a, b) == capacities(y, short, long)
                        args = ((x, y, short, long) if plans % 2 == 0 else
                                (7*y+5, 7*x+3, 7*long, 7*short))
                        count, plan = bounds(*args)
                        assert count == n and plan.count == n, (args, n, count)
                        if n:
                            assert verify(*args, n, plan)
                        assert not verify(*args, n+1, plan)
                        boxes = [g for i in range(plan.slots) if (g := plan.grid_at(i))]
                        check(*args, n, boxes)
                        if repository:
                            sweep(*args, n, boxes)
                            if (short, long) != (a, b):
                                _repository_origins(plan, boxes, point)
                                lifted += len(boxes)
                        at = 0
                        for g in boxes:
                            for shift in {0, g.rows*g.columns-1}:
                                row, col = divmod(shift, g.columns)
                                tile = Grid(g.x+col*g.w, g.y+row*g.h, g.w, g.h, 1, 1)
                                assert plan.tile_at(at+shift) == tile
                                observations += 1
                            at += g.rows*g.columns
                        assert at == n
                        grids += len(boxes)
                        plans += 1
    print(plans, 'plans,', grids, 'grids,', observations, 'tile checks')
    if repository:
        print(plans, 'repository sweeps,', lifted, 'lifted grid origins compared')


def audit_profiles():
    """Enumerate model parameters forward and compare both full capacity lists."""
    cases = matches = 0
    for d in range(2, 6):
        # h = (beta-1)*s+1 <= d bounds both beta and s.
        reference = {}
        for beta in range(2, d+1):
            for s in range(1, (d-1)//(beta-1)+1):
                a = beta*s+1
                b = d*a+1
                H = beta*b+(d+a-s)*a
                for q in range(s-1, 13, a):
                    key = capacities(q*b+1, a, b), capacities(H, a, b)
                    assert key not in reference
                    reference[key] = (beta, s, d, q)
        for short in range(2, 11):
            for rem in range(1, short):
                if gcd(rem, short) != 1:
                    continue
                long = d*short+rem
                heights = [(y, capacities(y, short, long))
                           for y in range(1, (d*(d+2)+1)*short)]
                for q in range(13):
                    for rest in range(short+1):
                        x = q*long+rest
                        if not x:
                            continue
                        width = capacities(x, short, long)
                        for y, height in heights:
                            expected = reference.get((width, height))
                            plan = _profile(x, y, short, long, False)
                            actual = None if plan is None else (
                                plan.beta, plan.s, plan.d, plan.q)
                            assert expected == actual, (x, y, short, long, expected, plan)
                            cases += 1
                            matches += actual is not None
    print(cases, 'capacity comparisons,', matches, 'matching models')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--repository', action='store_true',
                        help='also run the repository sweep and coordinate helpers')
    parser.add_argument('--profiles', action='store_true',
                        help='also compare the model recognizer with literal floor lists')
    options = parser.parse_args()
    if not __debug__:
        parser.error('the geometric audit requires enabled assertions')
    audit(repository=options.repository)
    if options.profiles:
        audit_profiles()
