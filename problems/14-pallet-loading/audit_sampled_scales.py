"""Finite audit of the sampled scale inequalities.

Run with Python 3.10+ and the project modules on the import path. Default
checks cover small boards and the paper examples. For the fixed Cover IIIB
table pass --cover DIRECTORY --five EXECUTABLE with the three inputs of
compare_cover.py and the compiled five.cpp. No files are downloaded.
Use --standalone to omit checks against the production solver.

The reference computation enumerates fitting sums and ratios. It uses
compare_cover's direct integer convolutions and original sample test. No
production hull, first-cell reduction or split search is used by the oracle.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import ceil, floor, gcd
from pathlib import Path
import subprocess

from compare_cover import capacity, geometry, inputs, sample


@lru_cache(None)
def cells(W, u, v):
    """All positive support bends, plus each integer wall up to the last bend.

    Entry p contains the ratio at wall p and the interior bends of [p,p+1).
    The last cell contains only its left endpoint. After it the support
    slope is W//v. Include P+1 even if the last bend is at P or zero.
    """
    lines = [((W-j*v)//u, j) for j in range(W//v+1)]
    bends = set()
    for (i, j), (h, r) in combinations(lines, 2):
        if i > h:
            z = F(i-h, r-j)
            x = i+j*z
            if all(a+b*z <= x for a, b in lines):
                bends.add((x, z))
    start = W//u
    end = max([start+1] + [ceil(x) for x, z in bends])
    out = {}
    for p in range(start, end+1):
        ratio = min(F(p-i, j) for i, j in lines if j)
        out[p] = [(F(0), ratio)]
    for x, z in sorted(bends):
        if x != floor(x):
            out[floor(x)].append((x-floor(x), z))
    return out


def marginal(W, H, u, v, k, l):
    """Check all column ratios. k counts width-v tiles, l counts width-u."""
    levels = cells(W, u, v)
    for p, probes in levels.items():
        left = capacity(H, u, v, p)[l]
        if left < ceil(k*probes[0][1]):
            return False
        for t, z in probes[1:]:
            right = capacity(H, u, v, p+1)[l]
            if (1-t)*left+t*right < k*z:
                return False
    # Each extra column adds at least H//u by putting only u's on it.
    # This covers the final ray since k <= (W//v)*(H//u).
    return True


def simultaneous(W, H, u, v, k, l):
    """Reachability of integer heights by a direct concave sequence search.

    Keep the largest last difference reaching each height. A larger value
    allows every continuation of a smaller one. Extend a final height by
    slope Q. This is feasible under the elementary orientation bounds.
    """
    Q = H//u
    levels = cells(W, u, v)
    P = min(levels)
    cap = {p: capacity(H, u, v, p)[l] for p in levels}
    low = {p: ceil(k*pts[0][1]) for p, pts in levels.items()}
    if any(low[p] > cap[p] for p in levels):
        return False
    states = {c: max(cap.values()) for c in range(low[P], cap[P]+1)}
    for p in range(P, max(levels)):
        nxt = {}
        for c, slope in states.items():
            least = max(Q, low[p+1]-c)
            for t, z in levels[p][1:]:
                least = max(least, ceil((k*z-c)/t))
            for d in range(least, min(slope, cap[p+1]-c)+1):
                nxt[c+d] = max(nxt.get(c+d, 0), d)
        states = nxt
    return bool(states)


def reference(W, H, a, b, k, l):
    """Both orientations fit, with a < b and k the long-horizontal count."""
    if k > W//b*(H//a) or l > W//a*(H//b):
        return False
    for u, v, x, y in ((a, b, k, l), (b, a, l, k)):
        good = marginal(W, H, u, v, x, y) and marginal(H, W, u, v, y, x)
        assert simultaneous(W, H, u, v, x, y) == good, (W, H, u, v, x, y)
        if not good:
            return False
    return True


def original(W, H, a, b, k, l):
    return sample(W, H, b, a, k, l) and sample(W, H, a, b, l, k)


def compare(dims, n, solver):
    W, H, a, b = dims
    assert W >= b and H >= b and 0 < a < b
    old, new = [], []
    for k in range(n+1):
        if original(*dims, k, n-k):
            old.append(k)
        ok = reference(*dims, k, n-k)
        if solver:
            assert solver.fits(*dims, n, k) == ok, (dims, n, k)
        if ok:
            new.append(k)
    assert set(new) <= set(old), (dims, n, old, new)
    return old, new


def old_arrays(W, H, u, v, k, l, peaks):
    """Check a printed witness for the sample test at the original lengths."""
    p, r = divmod(W, u)
    q, s = divmod(H, u)
    C, D = peaks[:2], peaks[2:]
    assert (u-r)*C[0]+r*C[1] >= k*v
    assert (u-s)*D[0]+s*D[1] >= l*v
    for i in (0, 1):
        assert 0 <= C[i] <= capacity(H, u, v, p+i)[l]
        assert 0 <= D[i] <= capacity(W, u, v, q+i)[k]
        for j in (0, 1):
            assert C[i]+D[j] <= (p+i)*(q+j)


def separate_pairs(W, H, u, v, k, l):
    """Produce witnesses chosen independently on each closed cell rectangle.

    For cells in either final ray the first left endpoint suffices. The
    orientation bounds make the required left heights increase by at most
    the opposite baseline per step, while the opposite requirements fall.
    """
    X, Y = cells(W, u, v), cells(H, u, v)

    def probes(table, p):
        yield from table[p]
        if p+1 in table:
            yield F(1), table[p+1][0][1]

    rows = []
    for p in X:
        for q in Y:
            A, B = list(probes(X, p)), list(probes(Y, q))
            M = [max(ceil(k*z-(q+i)*t) for t, z in A) for i in (0, 1)]
            N = [max(ceil(l*w-(p+i)*s) for s, w in B) for i in (0, 1)]
            assert M[0]+N[1] <= p*q and M[1]+N[0] <= p*q
            branch = int(M[0]+N[0] > p*q)
            c, d = M[branch], N[branch]
            C, D = [c, c+q+branch], [d, d+p+branch]
            assert min(C+D) >= 0
            for i in (0, 1):
                for j in (0, 1):
                    assert C[i]+D[j] <= (p+i)*(q+j)
            assert all((1-t)*C[0]+t*C[1] >= k*z for t, z in A)
            assert all((1-s)*D[0]+s*D[1] >= l*w for s, w in B)
            rows.append((u, p, q, *M, *N))
    return rows


def examples(solver):
    fixtures = [
        ((109, 109, 7, 12), 141, [68, 73], [], [
            (0, 0, 12, 7, 5, 7), (60, 0, 7, 12, 7, 5),
            (49, 60, 12, 7, 5, 7), (0, 49, 7, 12, 7, 5)]),
        ((214, 116, 11, 17), 132, [104], [], [
            (0, 0, 17, 11, 12, 1), (0, 11, 11, 17, 19, 1),
            (0, 28, 11, 17, 4, 5), (44, 28, 17, 11, 10, 8)]),
        ((37, 30, 3, 8), 46, [18], [18], [
            (0, 0, 8, 3, 4, 2), (0, 6, 8, 3, 2, 8),
            (16, 6, 3, 8, 7, 3)])]
    for dims, n, old, new, grids in fixtures:
        geometry(dims, n-1, grids)
        k = sum(i*j for x, y, u, v, i, j in grids if u > v)
        assert reference(*dims, k, n-1-k)
        assert compare(dims, n, solver) == (old, new)
        if solver:
            assert solver.fits(*dims, n-1, k)
    old_arrays(109, 109, 7, 12, 68, 73, (108, 123, 116, 132))
    old_arrays(109, 109, 12, 7, 73, 68, (42, 51, 39, 48))
    old_arrays(214, 116, 11, 17, 104, 28, (156, 167, 32, 53))
    old_arrays(214, 116, 17, 11, 28, 104, (14, 21, 57, 70))
    rows = separate_pairs(214, 116, 11, 17, 104, 28)
    rows += separate_pairs(214, 116, 17, 11, 28, 104)
    assert len(rows) == 22
    left, right = (capacity(214, 11, 17, p)[104] for p in (10, 11))
    assert (left, right) == (32, 53) and 2*left+3*right < 8*28
    print("Three examples, four original arrays and 22 cell rectangles passed.")


def small(solver):
    boards = splits = totals = 0
    for b in range(2, 7):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            for W in range(b, 11):
                for H in range(b, W+1):
                    boards += 1
                    for n in range(1, W*H//(a*b)+2):
                        compare((W, H, a, b), n, solver)
                        splits += n+1
                        totals += 1
    print("Small boards", boards, "totals", totals, "splits", splits)


def cover(directory, five, solver):
    files = ("status.tsv", "closed.tsv", "87_52_11_3.txt")
    table = inputs([(directory / name).read_bytes() for name in files])
    text = "".join(" ".join(map(str, (*key, r["LB_RPA"])))+"\n"
                   for key, r in table.items())
    lines = subprocess.run([str(five.resolve())], input=text, check=True,
                           text=True, stdout=subprocess.PIPE).stdout.splitlines()
    assert len(lines) == len(table) == 684
    tally = Counter()
    splits = n_old = n_new = 0
    for (key, row), line in zip(table.items(), lines):
        W, H, b, a = key
        dims = W, H, a, b
        n = int(row["UB_2009"])
        count, *coords = map(int, line.split())
        assert count == n-1 and len(coords) % 6 == 0
        grids = [coords[i:i+6] for i in range(0, len(coords), 6)]
        geometry(dims, count, grids)
        k = sum(i*j for x, y, u, v, i, j in grids if u == b)
        assert original(*dims, k, count-k) and reference(*dims, k, count-k)
        if solver:
            assert solver.fits(*dims, count, k)
        old, new = compare(dims, n, solver)
        splits += n+1
        n_old += len(old)
        n_new += len(new)
        tally[row["our_result"], bool(old), bool(new)] += 1

    assert (splits, n_old, n_new) == (94354, 619, 560)
    assert tally == {
        ("unknown", False, False): 225, ("unknown", True, False): 24,
        ("unknown", True, True): 276, ("UNSAT(LB+1)", False, False): 108,
        ("UNSAT(LB+1)", True, True): 50, ("closed_by_lobato_cplex", True, True): 1}
    print("Cover IIIB verified", len(lines), "lower layouts and", splits, "upper splits.")
    print("Surviving splits, original and simultaneous", n_old, n_new)
    print("Excluded boards, original and simultaneous", 333, 357)


def main():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cover", type=Path)
    parser.add_argument("--five", type=Path)
    parser.add_argument("--standalone", action="store_true")
    args = parser.parse_args()
    if bool(args.cover) != bool(args.five):
        parser.error("Supply --cover and --five together")
    solver = None
    if not args.standalone:
        import sample_split as solver
    examples(solver)
    small(solver)
    if args.cover:
        cover(args.cover, args.five, solver)


if __name__ == "__main__":
    main()
