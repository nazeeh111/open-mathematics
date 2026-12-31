"""Locate a comparison in the current formal reduction.

This is a coverage and scalar cross-check. It cannot replace either the
Lean builds or the recomputation of the local arithmetic in anc/replay.sh
of the comparison archive. Coordinates are (k, number of passes M).
"""
from pathlib import Path
from runpy import run_path
from collections import Counter, defaultdict
import re
import sys

HERE = Path(__file__).resolve().parents[1]
PROBLEM = HERE.parent
ROOT = PROBLEM / "monotonicity/lean/Prophet58"
COSTS = PROBLEM / "uniform-lower-bound"
OLD = run_path(str(PROBLEM / "adaptive-mesh/audit/cases.py"))
interval = OLD["interval"]


def limits():
    """Read the Lean decision tree instead of copying the table of thresholds."""
    data = (ROOT / "DilationBudget.lean").read_text()
    leaves = dict(re.findall(r"^def (\w+) : ℕ → ℕ := fun _ => (\d+)$", data, re.M))
    nodes = {n: (int(end), lower, upper) for n, end, lower, upper in
             re.findall(r"^def (\w+) : ℕ → ℕ := splice (\d+) (\w+) (\w+)$", data, re.M)}
    name = re.search(r"^def budget := (\w+)$", data, re.M).group(1)
    assert "if k ≤ x then a k else b k" in (ROOT / "DilationCover.lean").read_text()
    bound = {}
    for k in range(5, 2617):
        item = name
        for _ in range(1+len(nodes)):
            if item in leaves:
                bound[k] = int(leaves[item])
                break
            end, lower, upper = nodes[item]
            item = lower if k <= end else upper
        else:
            raise ValueError("cyclic budget tree")
    assert bound == OLD["limits"]()
    return bound


def formal(k, m, bound):
    if m == 18 and 5 <= k <= 9:
        return "horizon-comparison/anc/Pass18From5.lean (interval, coefficient 1/400)"
    if m == 18 and k >= 5:
        return "horizon-comparison/anc/Row18.lean (eighteen, strict)"
    if 18 <= m and 8*m + 108 <= k:
        return "horizon-comparison/anc/Comparison/Ratio.lean (many, strict)"
    if k == 5 and 4911 <= m <= 5000:
        return "horizon-comparison/anc/ChannelFive.lean (strongInterval, coefficient 1/400)"
    if k == 5 and m >= 2000:
        return "horizon-comparison/anc/LongFive.lean (margin, coefficient 1/4167)"
    return OLD["formal"](k, m, bound)


def masks(bound):
    """Independent enumeration of the logical intervals in Skew.remaining."""
    before, after = {}, {}
    for k in range(5, 1500):
        last = min(125000, bound[k])-1
        if k > 625:
            last = min(last, (625*k-1)//(k-625))
        allowed = interval(max(18, k//44+1), last)
        # Remove exactly the extra cases with k >= 8M for which the
        # coin comparison already applies.
        forbidden = interval(57, k//8) | interval(1, (k-640)//8)
        bits = allowed & ~forbidden
        assert bits == OLD["mask"](k, bound)
        before[k] = bits
        bits &= ~(1 << 18)
        bits &= ~interval(19, (k-108)//8)
        if k == 5:
            bits &= ~interval(2000, 5899)
        after[k] = bits
    for a, count in ((before, 11321285), (after, 11296390)):
        assert sum(v.bit_count() for v in a.values()) == count
    return after


def rectangles(query):
    # The second file is the corrected computation. All heights in both
    # files are bounds from external programs, checked separately.
    data = COSTS/"anc"
    upper = run_path(str(data/"check.py"))["upper"]
    lower = run_path(str(data/"alternate/independent.py"))["lower"]
    with (data/"rectangles.txt").open() as plans, (COSTS/"verified/rows.txt").open() as first, \
            (HERE/"verified/second-rows.txt").open() as second:
        for i, (plan, row, repair) in enumerate(zip(plans, first, second, strict=True), 1):
            l, u, m, b = map(int, plan.split()[:4])
            assert 5 <= l <= u and 13 <= m <= b <= 6000
            if query and not (l <= query[0] <= u and m <= query[1] <= b):
                continue
            for actual in (row, repair):
                number, c, z, fee = map(int, actual.split())
                assert number == i and 0 <= z and 0 <= fee and z+fee < c
                assert upper(l, m, c, 15250) and upper(l, m, z+fee, 15015)
                assert lower(l, m, u, b, c, z+fee) >= 2500000
            yield i, l, u, m, b
    assert i == 21118


def cover(left, query):
    sizes, used = Counter(), defaultdict(set)

    def assign(k, area, family, row):
        new = area & left.get(k, 0)
        if not new:
            return
        left[k] ^= new
        sizes[family] += new.bit_count()
        used[family].add(row)

    for i, l, u, m, b in rectangles(query):
        for k in range(l, min(1499, u)+1):
            assign(k, interval(m, min(b, 6000 if k <= 15 else 3000)), "rectangle", i)
    for i, mode, l, u, x, y in OLD["region_rows"]():
        if mode == "S":
            for k in range(l, u+1):
                assign(k, interval(x, left.get(k, 0).bit_length()-1), "strip", i)
        elif i == 41:
            assert (l,u,x,y) == (24,27,125,250)
            for k, bits in left.items():
                if k <= 720 or not bits:
                    continue
                a, b = (bits & -bits).bit_length()-1, bits.bit_length()-1
                assert a >= 3001
                assert l*l*(k+a) <= k*a and k*b <= u*u*(k+b)
                assert x*(k+b) <= 1000*k <= y*(k+a)
                assign(k, bits, "region", i)
    if any(left.values()):
        k = next(k for k in left if left[k])
        m = (left[k] & -left[k]).bit_length()-1
        raise ValueError(f"uncovered k={k}, T={k+m-1}, M={m}")
    if query:
        assert sum(sizes.values()) == 1
        family, = used
        i, = used[family]
        title = "rectangles.txt and rows.txt" if family == "rectangle" else "bands.txt and regions.txt"
        print(f"External arithmetic in the paper, {family} row {i} of {title}.")
        return
    assert sum(sizes.values()) == 11296390
    assert used["strip"] == set(range(12,40)) and used["region"] == {41}
    for family in ("rectangle","strip","region"):
        print(f"{family:10} {sizes[family]:10,} pairs {len(used[family]):7,} contributing rows")
    print("Original Lean reduction   11,321,285")
    print("Newly discharged             24,895")
    print("Remaining in Lean         11,296,390")
    print("Counts concern weak and strict decrease. The 1/400 bound has its own formal range.")


def main(args):
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    bound = limits()
    pending = masks(bound)
    if not args:
        return cover(pending, None)
    if len(args) != 2:
        raise SystemExit("Usage: python3 -I -B audit/cases.py [k T]")
    k, t = map(int, args)
    if not 1 <= k <= t:
        raise SystemExit("Need 1 <= k <= T")
    m = t+1-k
    print(f"{k} selections, {t} versus {t+1} draws, {m} longer-game passes.")
    name = formal(k, m, bound)
    bits = pending.get(k, 0)
    if name:
        assert m >= bits.bit_length() or not (bits >> m) & 1
        print("Lean proof in", name)
    else:
        assert m < bits.bit_length() and (bits >> m) & 1
        cover({k: 1 << m}, (k,m))


if __name__ == "__main__":
    main(sys.argv[1:])
