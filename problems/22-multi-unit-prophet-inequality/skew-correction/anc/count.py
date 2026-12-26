"""Count the residual pairs independently in both coordinates."""

import re
import sys
from bisect import bisect_right
from collections import Counter
from pathlib import Path


def read(path):
    items = []
    for line in path.read_text(encoding="ascii").splitlines():
        lo, hi, b = map(int, line.split())
        if lo != (5 if not items else items[-1][1] + 1) or hi < lo or b <= 0:
            raise ValueError("capacity table")
        items.append((lo, hi, b))
    if len(items) != 79 or items[-1][1] != 2616:
        raise ValueError("incomplete capacity table")
    return items


def match(entries, folder):
    # Decode the actual binary search tree supplied in the Lean archive.
    # Each internal node names its left and right children explicitly.
    source = (folder / "DilationBudget.lean").read_text()
    cover = (folder / "DilationCover.lean").read_text()
    if (
        "def splice (x : ℕ) (a b : ℕ → ℕ) (k : ℕ) := if k ≤ x then a k else b k\n"
        not in cover
    ):
        raise ValueError("lookup semantics")
    tree = {}
    for line in source.splitlines():
        if not line.startswith("def "):
            continue
        leaf = re.fullmatch(r"def (rule\d+) : ℕ → ℕ := fun _ => (\d+)", line)
        node = re.fullmatch(
            r"def (node\d+_\d+) : ℕ → ℕ := splice (\d+) (\w+) (\w+)", line
        )
        if leaf:
            tree[leaf[1]] = int(leaf[2])
        elif node:
            tree[node[1]] = int(node[2]), node[3], node[4]
        elif line != "def budget := node00_79":
            raise ValueError(line)

    def interval(name, lo, hi):
        obj = tree.pop(name)
        if isinstance(obj, int):
            return [(lo, hi, obj)]
        split, left, right = obj
        if not lo <= split < hi:
            raise ValueError("branch point")
        return interval(left, lo, split) + interval(right, split + 1, hi)

    if (
        "def budget := node00_79\n" not in source
        or interval("node00_79", 5, 2616) != entries
        or tree
    ):
        raise ValueError("capacity table and Lean function disagree")
    print("Matched all 79 pieces of the Lean budget function")


def valid(m, k):
    return (
        k < 44 * m
        and (k < 8 * m or (m < 57 and k < 8 * m + 640))
        and k * m < 625 * (k + m)
    )


def by_capacity(entries):
    B = {k: b for lo, hi, b in entries for k in range(lo, hi + 1)}
    assert max(B[k] for k in range(5, 642)) == 22900
    assert (642 - 625) * 24245 >= 642**2
    assert 5624 * 704 >= 625 * (5624 + 704)
    count = 0
    peaks = [0, 0, 0]
    for k in range(5, 22496):
        end = min(124999, B.get(k, 125000) - 1)
        if k > 625:
            end = min(end, (625 * k - 1) // (k - 625))
        a = max(18, k // 44 + 1, (k - 640) // 8 + 1)
        c = max(57, k // 8 + 1)
        for l, r in ((a, min(end, 56)), (c, end)):
            if l > r:
                continue
            assert valid(l, k) and valid(r, k)
            count += r - l + 1
            peaks = list(map(max, peaks, (k, r, r + k)))
    return count, tuple(peaks)


def by_rejections(entries):
    # Invert the uncapped inequalities by bisection. Remove the active
    # intervals of the capacity table, without computing a bound on M.
    last = largest = longest = (0, 0)
    by_hit = Counter()
    starts = [lo for lo, _, _ in entries]
    for m in range(18, 125000):
        l, r = 4, 44 * m
        while r - l > 1:
            t = (l + r) // 2
            if valid(m, t):
                l = t
            else:
                r = t
        assert valid(m, l) and not valid(m, l + 1)
        if l > entries[-1][1]:
            by_hit[-1] += l - entries[-1][1]
        peak = l if l > entries[-1][1] else 0
        for i in range(bisect_right(starts, l)):
            a, b, d = entries[i]
            if m >= d:
                continue
            b = min(b, l)
            by_hit[i] += b - a + 1
            peak = max(peak, b)
        if peak:
            last = max(last, (m, peak))
            largest = max(largest, (peak, m))
            longest = max(longest, (m + peak, peak))
    assert (largest, last, longest) == ((5623, 703), (23602, 642), (24244, 642))
    return sum(by_hit.values()), (largest[0], last[0], longest[0])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use python3 -I -B count.py")
    ranges = read(Path(__file__).with_name("bounds.txt"))
    if len(sys.argv) > 2:
        raise SystemExit("Expected at most one library directory")
    root = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).resolve().parent / "lean" / "Prophet58"
    )
    if root.is_dir() or len(sys.argv) > 1:
        match(ranges, root)
    one, two = by_capacity(ranges), by_rejections(ranges)
    assert one == two == (12743538, (5623, 23602, 24244))
    assert 145319847 - one[0] == 132576309
    print("Capacity and rejection counts", one[0], two[0])
    print("Pairs removed from the previous reduction", 145319847 - one[0])
    print("Maximal capacity, rejection budget and longer horizon", *one[1])
