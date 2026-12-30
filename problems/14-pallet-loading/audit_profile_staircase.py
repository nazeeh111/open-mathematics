"""Check sharp grid counts, affine records and small guillotine optima."""
from itertools import combinations
from random import Random
import sys

import profile_staircase as st
from audit_profile_four import guillotine, tree
from profile_splits import optimum, sampled


def rectangles(a, b, runs):
    """Expand small records directly. Also checks individual grid access."""
    boxes, count = [], {a: 0, b: 0}
    for n, x, y, w, h, c, r, dx, dc in runs:
        for i in range(n):
            assert st.grid_at(b, runs, len(boxes)) == (x, y, w, h, c, r)
            boxes.append((x, y, x+w*c, y+h*r))
            count[w] += c*r
            x, y, c = x+dx, y+b, c+dc
    return boxes, count[b], count[a]


def overlap(a, b):
    return a[0] < b[2] and b[0] < a[2] and a[1] < b[3] and b[1] < a[3]


def test_collision():
    """Repeated and singleton records, including shrinking progressions."""
    rng = Random(135521)

    def record(a, b, single):
        n = 1 if single else rng.randrange(2, 15)
        w, h = (a, b) if rng.randrange(2) else (b, a)
        rows = rng.randrange(1, 25) if single else 1
        dc = rng.randrange(-4, 5)
        c = rng.randrange(1, 6)+max(0, -dc*(n-1))
        return st.Run(n, rng.randrange(120), rng.randrange(120), w, h, c, rows,
                      rng.randrange(-8, 9), dc)
    yes = 0
    for i in range(10000):
        a = rng.randrange(1, 9)
        b = a+rng.randrange(1, 16)
        x, y = record(a, b, i%2 == 0), record(a, b, i%4 < 2)
        xx = rectangles(a, b, (x,))[0]
        yy = rectangles(a, b, (y,))[0]
        truth = any(overlap(X, Y) for X in xx for Y in yy)
        yes += truth
        assert st._collide(b, x, y) == st._collide(b, y, x) == truth
    print("Pairwise collision comparisons", i+1, "overlapping", yes)


def check_family(cross=None):
    probes = yes = no = trees = 0
    for d in range(3, 14):
        for g in range(1, 9):
            bounds = (guillotine(d*(d-1)*g, d*(d+2), (d, d), (d-1, d+1))
                      if d <= 5 and g <= 3 else None)
            for q in range(g):
                for e in range(1, d-1):
                    instance = st.instance(d, g, q, e)
                    W, H, a, b, k, l = instance
                    assert optimum(W, H, a, b).total == k+l+g-q
                    assert sampled(*instance)
                    assert not sampled(W, H, a, b, k+1, l)
                    runs = st.plan(d, g, q, e)
                    assert (runs is not None) == (e <= q)
                    if bounds is not None:
                        assert bounds[l] < k
                        if e == 1 and q:
                            assert bounds[l] == k-1
                        trees += 1
                    if cross is not None:
                        actual = cross.maximum(W, H, a, b, l)
                        assert (actual == k) if e <= q else (actual < k)
                        if runs:
                            assert cross.verify(*instance, runs)
                            assert cross.verify(*instance, cross.solve(*instance))
                    probes += 1
                    if not runs:
                        no += 1
                        continue
                    assert len(runs) == 5 and st.verify_runs(*instance, runs)
                    boxes, actual_k, actual_l = rectangles(a, b, runs)
                    assert len(boxes) == 3*d+2
                    assert (actual_k, actual_l) == (k, l)
                    assert all(0 <= x < X <= W and 0 <= y < Y <= H for x, y, X, Y in boxes)
                    assert not any(overlap(x, y) for x, y in combinations(boxes, 2))
                    assert not tree(boxes)
                    assert not st.verify_runs(*instance, runs[1:])
                    damaged = (runs[0], runs[1]._replace(x=0), *runs[2:])
                    assert not st.verify_runs(*instance, damaged)
                    yes += 1
    print("Sampled pairs, feasible, excluded, guillotine comparisons", probes, yes, no, trees)
    if cross:
        print("Agreement with the Interleaved layers maximum and verifier", probes, yes)


def all_counts(cross=None):
    probes = maxima = 0
    for d in range(3, 10):
        for g in range(1, 7):
            for l in range(d*d*g+2):
                board, k, runs = st.frontier(d, g, l)
                if cross:
                    assert k == cross.maximum(*board, l), (d, g, l, k)
                probes += 1
                if k < 0:
                    assert runs is None and l > d*d*g
                    continue
                assert st.verify_runs(*board, k, l, runs), (d, g, l, k, runs)
                boxes, x, y = rectangles(*board[2:], runs)
                assert (x, y) == (k, l)
                assert not any(overlap(x, y) for x, y in combinations(boxes, 2))
                assert sampled(*board, k, l)
                maxima += 1
    print("All vertical counts tested, positive maxima checked", probes, maxima)


def main():
    cross = None
    if sys.argv[1:] == ["--interop"]:
        import interleaved_layers as cross
    elif sys.argv[1:]:
        raise SystemExit("optional flag --interop")
    test_collision()
    check_family(cross)
    all_counts(cross)
    d = 2**2048+57
    for g, q, e in ((2, 1, 1), (d, d-1, d-2), (d, d-2, 3), (d, 0, 2)):
        case = st.instance(d, g, q, e)
        runs = st.plan(d, g, q, e)
        if not q:
            assert runs is None
            continue
        assert st.verify_runs(*case, runs)
        assert sum(r.times for r in runs) == 3*d+2
        for index in (0, 1, d, d+1, 2*d, 3*d, 3*d+1):
            x, y, w, h, c, r = st.grid_at(case[3], runs, index)
            assert 0 <= x < x+w*c <= case[0] and 0 <= y < y+h*r <= case[1]
    print("Large checks at d of", d.bit_length(), "bits, five records, last grid accessible")
    print("All checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
