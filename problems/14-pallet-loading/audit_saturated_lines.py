"""Reproduce the comparisons in Saturated lines in pallet loading.

Default checks compare the capacity formula to convolution on small data,
and the inequalities to geometric placements and explicit sample profiles.
For Cover IIIB use --cover DIRECTORY --five EXECUTABLE as described in
audit_sampled_scales.py. No data are downloaded or altered by this script.
"""
import argparse
from collections import Counter
from functools import lru_cache
from math import gcd
from pathlib import Path
from random import Random
import subprocess

from audit_sampled_scales import cells
from compare_cover import capacity, geometry, inputs
import saturated_lines as sl


@lru_cache(32768)
def degrees(H, u, v, p, g, total):
    """Convolve p unrestricted lists of degrees g through floor(H/v)-1."""
    h = H//v-1
    if total < p*g or total > p*h:
        return -1
    if not p:
        return 0
    left = max(g, total-(p-1)*h)
    right = min(h, total-(p-1)*g)
    return max((H-d*v)//u+degrees(H, u, v, p-1, g, total-d)
               for d in range(left, right+1))


def exact(H, u, v, p, J, f, g):
    """Try every possible number of degree-Q lines and convolve the rest."""
    Q = H//v
    if not p*g <= J <= p*Q:
        return -1
    best = -1
    for t in range(min(f, J//Q)+1):
        value = degrees(H, u, v, p-t, g, J-t*Q)
        if value >= 0:
            best = max(best, t*((H-Q*v)//u)+value)
    return best


def test(W, H, u, v, K, J, f, g):
    """Test the two sizes via pairwise support-line intersections."""
    P = W//u
    if f == P and not g:
        c, e = [capacity(H, u, v, p)[J] for p in (P, P+1)]
    else:
        c = exact(H, u, v, P, J, f, g)
        e = exact(H, u, v, P+1, J, f, 0)
    if min(c, e) < 0:
        return False
    probes = cells(W, u, v)
    if K*probes[P+1][0][1] > e:
        return False
    return all(K*z <= c+t*(e-c) for t, z in probes[P])


def survivors(W, H, a, b, n, k):
    """Number of passed tests, first round, second round and stabilization."""
    if k > W//b*(H//a) or n-k > W//a*(H//b):
        return 0
    result = 3
    for u, v, K, J in ((a, b, k, n-k), (b, a, n-k, k)):
        x = (W, H, u, v, K, J)
        y = (H, W, v, u, K, J)
        P, Q = W//u, H//v
        if not test(*x, P, 0) or not test(*y, Q, 0):
            return 0
        f = g = 0
        for i in range(1, P+Q+2):
            a1 = next((t for t in range(f, P+1) if test(*x, t, g)), None)
            b1 = next((t for t in range(g, Q+1) if test(*y, t, f)), None)
            if a1 is None or b1 is None:
                # A rejection after round two passes exactly two of the
                # reported tests, regardless of how late the rejection is.
                result = min(result, i-1, 2)
                break
            if (a1, b1) == (f, g):
                break
            f, g = a1, b1
        else:
            raise AssertionError("monotone iteration did not stop")
    return result


def replay(dims, n, k):
    *_, a, b = dims
    assert 0 < a < b <= min(dims[:2])
    out = survivors(*dims, n, k)
    checks = [sl.fits(*dims, n, k, rounds=1), sl.fits(*dims, n, k),
              sl.partition_fits(*dims, n, k, cutoff=max(dims[:2])//a)]
    assert checks == [out >= i for i in (1, 2, 3)], (dims, n, k, out, checks)
    return out


def placements(W, H, a, b):
    """All orientation counts from exact integral placements on a tiny board."""
    end = W*H

    @lru_cache(None)
    def visit(i, mask):
        if i == end:
            return {(0, 0)}
        if mask & 1:
            return visit(i+1, mask >> 1)
        out = set(visit(i+1, mask >> 1))
        for width, height in ((b, a), (a, b)):
            if i % W + width > W or i // W + height > H:
                continue
            place = sum(((1 << width)-1) << (W*r) for r in range(height))
            if not place & mask:
                for k, l in visit(i+1, (mask | place) >> 1):
                    out.add((k + (width == b), l + (width == a)))
        return out

    return visit(0, 0)


def small():
    counts = Counter()
    for b in range(2, 6):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            for W in range(b, 8):
                for H in range(b, W+1):
                    dims = W, H, a, b
                    possible = placements(*dims)
                    counts["boards"] += 1
                    counts["nonempty placements"] += len(possible)-1
                    for n in range(1, W*H//(a*b)+2):
                        counts["totals"] += 1
                        ok = []
                        for k in range(n+1):
                            count = replay(dims, n, k)
                            counts["splits"] += 1
                            if count == 3:
                                ok.append(k)
                            elif (k, n-k) in possible:
                                raise AssertionError((dims, n, k))
                        witness = sl.split(*dims, n)
                        assert (witness in ok if ok else witness is None)
    print("Tiny board checks", dict(counts))

    rng = Random(18851)
    for _ in range(3000):
        u, v = rng.sample(range(1, 17), 2)
        H, p = rng.randrange(max(u, v), 9*max(u, v)), rng.randint(1, 14)
        q = H//v
        f, g = rng.randint(0, p), rng.randint(0, q)
        J = rng.randint(max(0, p*g-1), p*q+1)
        args = H, u, v, p, J, f, g
        assert exact(*args) == sl._capacity(*args), args
    print("Direct convolution agreed on 3000 capacity problems.")


def cover(directory, five):
    names = ("status.tsv", "closed.tsv", "87_52_11_3.txt")
    table = inputs([(directory / name).read_bytes() for name in names])
    text = "".join(" ".join(map(str, (*key, r["LB_RPA"])))+"\n"
                   for key, r in table.items())
    result = subprocess.run([str(five.resolve())], input=text, check=True,
                            text=True, stdout=subprocess.PIPE)
    layouts = result.stdout.splitlines()
    assert len(layouts) == len(table) == 684
    sizes, boards = Counter(), Counter()
    biggest = 0
    for i, ((key, row), output) in enumerate(zip(table.items(), layouts)):
        W, H, b, a = key
        dims = W, H, a, b
        biggest = max(biggest, W//a, H//a)
        n = int(row["UB_2009"])
        count, *coords = map(int, output.split())
        assert count == n-1 and len(coords) % 6 == 0
        grids = [coords[j:j+6] for j in range(0, len(coords), 6)]
        geometry(dims, count, grids)
        k = sum(r*s for x, y, u, v, r, s in grids if u == b)
        assert replay(dims, count, k) == 3, (dims, count, k)
        out = [replay(dims, n, k) for k in range(n+1)]
        sizes.update(out)
        boards[row["our_result"], max(out)] += 1
        answer = sl.split(*dims, n)
        assert (answer is None if max(out) < 3 else out[answer] == 3)
        if (i+1) % 200 == 0:
            print("Boards replayed", i+1, flush=True)
    assert biggest == 32
    assert sizes == {0: 93794, 1: 191, 3: 369}
    assert boards == {
        ("unknown", 0): 249, ("unknown", 1): 67, ("unknown", 3): 209,
        ("UNSAT(LB+1)", 0): 108, ("UNSAT(LB+1)", 1): 21,
        ("UNSAT(LB+1)", 3): 29, ("closed_by_lobato_cplex", 1): 1}
    print("Verified 684 lower layouts and", sum(sizes.values()), "upper splits.")
    for passed in (1, 2, 3):
        surviving = sum(v for i, v in sizes.items() if i >= passed)
        excluded = sum(v for (status, i), v in boards.items() if i < passed)
        print("Test", passed, "surviving splits", surviving,
              "excluded boards", excluded)
    print("Counts by source and tests passed", dict(sorted(boards.items())))


def main():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cover", type=Path)
    parser.add_argument("--five", type=Path)
    args = parser.parse_args()
    if bool(args.cover) != bool(args.five):
        parser.error("Supply --cover and --five together")
    small()
    if args.cover:
        cover(args.cover, args.five)


if __name__ == "__main__":
    main()
