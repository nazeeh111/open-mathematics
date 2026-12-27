"""Locate one adjacent comparison, or match the whole Lean reduction to both tables.

Run in the repository with Python 3.10+. This checks the parameter ranges
and the scalar inequalities given the two recorded sets of cost bounds.
Recompute the local bounds separately with uniform-lower-bound/anc/replay.sh.
"""

from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import sys

HERE = Path(__file__).resolve().parents[1]
PROOF = HERE.parent / "uniform-lower-bound"
DATA = PROOF / "anc"
RESULT = PROOF / "verified"
S = 1 << 46


def check_records():
    # Bind the input geometry, cost outputs and scalar tests to the exact
    # public versions used in the two replays of Sections 6 and 7.
    names = ("anc/rectangles.txt", "anc/bands.txt", "verified/rows.txt",
             "verified/second-rows.txt", "verified/regions.txt",
             "verified/second-regions.txt", "anc/check.py", "anc/alternate/independent.py")
    items = "".join(sha256((PROOF / name).read_bytes()).hexdigest() + "  " + name + "\n"
                    for name in names)
    if sha256(items.encode()).hexdigest() != "a9352c10b24826a8b675bbd6a4c51ae45d33f491d8eab5e5a3fd0d274c0574d5":
        raise ValueError("the cost tables or their scalar tests have changed")


def limits():
    counts = run_path(str(HERE / "anc/intervals.py"))
    rows = counts["load"](HERE / "anc/bounds.txt")
    return {k: b for l, u, b in rows for k in range(l, u+1)}


def formal(k, m, bound):
    """A sufficient formal result, using M = T+1-k. All inequalities are exact."""
    if k <= 4:
        return "uniform-lower-bound/anc/Check.lean (direct_outer)"
    if k >= 1500:
        return "adaptive-mesh/anc/Check.lean (original)"
    if k+m >= 24245 or m >= 23603:
        return "skew-correction/anc/Check.lean (direct_long)"
    if k*m >= 625*(k+m):
        return "skew-correction/anc/Check.lean (direct_gain)"
    if (m <= 17 or k >= 44*m or m >= bound[k] or
            (k >= 8*m and (m >= 57 or k >= 8*m+640))):
        return "adaptive-mesh/anc/Check.lean (beyond)"
    return None


def rectangle_rows(query):
    """Read both independent outcomes for each common input in one pass."""
    one = run_path(str(DATA / "check.py"))["upper"]
    two = run_path(str(DATA / "alternate/independent.py"))["lower"]
    with (DATA / "rectangles.txt").open() as inputs, (RESULT / "rows.txt").open() as first, \
            (RESULT / "second-rows.txt").open() as second:
        for i, (line, a, b) in enumerate(zip(inputs, first, second, strict=True), 1):
            l, u, m, h = map(int, line.split()[:4])
            assert 5 <= l <= u and 13 <= m <= h <= 6000
            if query and not (l <= query[0] <= u and m <= query[1] <= h):
                continue
            for record in (a, b):
                row, c, z, fee = map(int, record.split())
                assert row == i and min(z, fee) >= 0 and z+fee < c
                assert one(l, m, c, 15250) and one(l, m, z+fee, 15015)
                assert two(l, m, u, h, c, z+fee) >= 2500000
            yield i, l, u, m, h
    assert i == 21118


def region_rows():
    loss = run_path(str(DATA / "alternate/independent.py"))["spline_loss"]
    with (DATA / "bands.txt").open() as inputs, (RESULT / "regions.txt").open() as first, \
            (RESULT / "second-regions.txt").open() as second:
        for i, (line, a, b) in enumerate(zip(inputs, first, second, strict=True), 1):
            plan = line.split()
            mode = plan[0]
            l, u, x, y = map(int, plan[1:5])
            for record in (a, b):
                fields = record.split()
                assert fields[:6] == [str(i)] + plan[:5]
                c, z, err, fee, j, delta = map(int, fields[6:])
                assert min(z, err, fee) >= 0 and 1 <= j <= int(plan[8])
                assert delta == c - 1024*(z+err+fee) and 20000*delta >= 47*S
                loss(c, mode, l, u, x, y)
            if mode == "S":
                assert 5 <= l <= u <= 720 and x in (3001,6001) and y == 0
            else:
                assert mode == "D" and 24 <= l < u <= 90 and 0 <= x < y <= 1000
            yield i, mode, l, u, x, y
    assert i == 58


def interval(l, u):
    return (1 << (u+1)) - (1 << l) if l <= u else 0


def mask(k, bound):
    """Bit m is set exactly when (k,m) satisfies Section 8."""
    top = bound[k]-1
    if k > 625:
        top = min(top, (625*k-1)//(k-625))
    lo = max(18, k//44+1, (k-640)//8+1)
    return interval(lo, min(top,56)) | interval(max(57,k//8+1), top)


def assemble(bound, query=None):
    check_records()
    # Work by capacity. Each bit records one number of rejections.
    if query:
        k, m = query
        assert mask(k, bound) & (1 << m)
        left = {k: 1 << m}
    else:
        left = {k: mask(k, bound) for k in range(5, 1500)}
    sizes = Counter()
    used = defaultdict(set)
    answer = []

    def apply(k, allowed, family, row):
        take = left.get(k,0) & allowed
        if not take:
            return
        if query and query[0] == k and (take >> query[1]) & 1:
            answer.append((family,row))
        left[k] ^= take
        sizes[family] += take.bit_count()
        used[family].add(row)

    for i, l, u, m, h in rectangle_rows(query):
        for k in range(l, min(1499,u)+1):
            apply(k, interval(m, min(h, 6000 if k <= 15 else 3000)), "rectangle", i)
    for i, mode, l, u, x, y in region_rows():
        if mode == "S":
            for k in range(l,u+1):
                apply(k, interval(x, left.get(k,0).bit_length()-1), "strip", i)
        elif i == 41:
            # No other two-parameter region is needed. D and k/(k+m)
            # are monotone in opposite directions at fixed k.
            assert (l,u,x,y) == (24,27,125,250)
            for k, bits in left.items():
                if not bits or k <= 720:
                    continue
                a, b = (bits & -bits).bit_length()-1, bits.bit_length()-1
                assert a >= 3001
                assert l*l*(k+a) <= k*a and k*b <= u*u*(k+b)
                assert x*(k+b) <= 1000*k <= y*(k+a)
                apply(k, bits, "region", i)
    if any(left.values()):
        k = next(k for k in left if left[k])
        m = (left[k] & -left[k]).bit_length()-1
        raise ValueError(f"uncovered k={k}, T={k+m-1}, M={m}")
    if query:
        assert sum(sizes.values()) == 1
        (family, row), = answer
        if family == "rectangle":
            print("Section 6 of reach.pdf, row", row, "of rectangles.txt, rows.txt and second-rows.txt")
        else:
            print("Section 7 of reach.pdf, row", row, "of bands.txt, regions.txt and second-regions.txt")
        print("Both recorded cost bounds pass the scalar comparison.")
    else:
        assert sizes == {"rectangle": 3356480, "strip": 7916298, "region": 48507}
        assert sum(sizes.values()) == 11321285
        assert used["strip"] == set(range(12,40)) and used["region"] == {41}
        for family in ("rectangle", "strip", "region"):
            print(f"{family}    {sizes[family]:,} pairs    {len(used[family]):,} contributing rows")
        print("All 11,321,285 pairs covered in both records.")
        print("Used bands 12 through 39 and 41.")


def main(args):
    if not __debug__:
        raise SystemExit("Keep Python assertions enabled")
    bound = limits()
    if not args:
        return assemble(bound)
    if len(args) != 2:
        raise SystemExit("Usage: python3 -I -B audit/cases.py [k T]")
    k, t = map(int, args)
    if not 1 <= k <= t:
        raise SystemExit("Expected integers 1 <= k <= T")
    m = t+1-k
    print(f"k={k}, T={t}, longer horizon={t+1}, M={m}")
    proof = formal(k, m, bound)
    if proof:
        print("Lean proof in", proof)
    else:
        print("The general proof uses external arithmetic here.")
        assemble(bound,(k,m))


if __name__ == "__main__":
    main(sys.argv[1:])
