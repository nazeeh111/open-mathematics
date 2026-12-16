"""Test the limits of the selection criteria. All reported comparisons are exact."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from runpy import run_path

impl = run_path(str(Path(__file__).with_name("dense-cuts.py")))


def count(g, edge=None):
    h = list(g)
    if edge is not None:
        i, j = edge
        assert h[i] >> j & 1 and not h[j] >> i & 1
        h[i] ^= 1 << j
        h[j] ^= 1 << i
    ans = Counter()

    def visit(root, u, free, length):
        if length >= 3 and h[u] >> root & 1:
            ans[length] += 1
        reach = h[u] & free
        while reach:
            b = reach & -reach
            visit(root, b.bit_length()-1, free-b, length+1)
            reach -= b

    for i in range(len(h)):
        visit(i, i, (1 << len(h))-(2 << i), 1)
    return ans


def check_order(g):
    n = len(g)
    for i in range(n):
        assert g[i] < 1 << n and not g[i] >> i & 1
        seen = {i}
        for _ in range(n):
            seen |= {v for u, v in impl["arcs"](g) if u in seen}
        assert len(seen) == n
    for i, j in combinations(range(n), 2):
        assert (g[i] >> j ^ g[j] >> i) & 1


def examples():
    g = (64, 17, 275, 7, 9, 31, 3134, 127, 251, 511, 959, 1983)
    check_order(g)
    t, err = impl["scaling"](g)
    ratio = {(i, j): t[i]/t[j] for i, j in impl["arcs"](g)}
    a = (7, 6)
    b = max(ratio, key=ratio.get)
    # An additive error bound of 2*err applies to log of a single quotient.
    assert (ratio[a]-2)/ratio[a] > 2*err
    assert all((ratio[b]-x)/ratio[b] > 4*err for e, x in ratio.items() if e != b)
    before, weak, strong = [sum(count(g, e).values()) for e in (None, a, b)]
    assert before == 2376 and weak == 2415 and strong < before
    print("order 12 rows", *g)
    print("base", before, "ratio above 2 at", *a, "after", weak,
          "unique maximum at", *b, "after", strong)
    g = (6, 12, 24, 17, 3)
    check_order(g)
    assert all(x.bit_count() == 2 for x in g)
    pre, post = count(g), count(g, (0, 1))
    assert pre[5] == post[5] and sum(post.values()) < sum(pre.values())
    print("order 5 regular rows", *g)
    print("all ratios 1, arc 0 1, lengths 3-5 before", *(pre[i] for i in range(3, 6)),
          "after", *(post[i] for i in range(3, 6)))


def cuts(g, total, changes):
    check_order(g)
    n = len(g)
    for deleted in (0, 3):
        v = set(range(deleted, n))
        seq = sorted(v, key=lambda x: (sum(g[y] >> x & 1 for y in v), x))
        visible = []
        for i in range(1, len(seq)):
            early, late = set(seq[:i]), set(seq[i:])
            F = [(u, w) for u, w in changes if u in late and w in early]
            if not F:
                continue
            d = max(Counter(x for e in F for x in e).values())
            delta = sum(changes[e] for e in F)
            visible.append((Fraction(len(F), (d+deleted)**2), i, len(F), d, delta))
        x, i, q, d, delta = max(visible)
        assert x < (324 if deleted == 0 else 5120)
        print("n", n, "removed", deleted, "largest prefix ratio", x,
              "at", i, "q", q, "d", d, "sum in full tournament", delta)
    # In any partition, q <= d min(|A|,|B|). The asymptotic conditions
    # cannot be inferred from these finite test cases.
    assert n//2 < 324


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization")
    examples()
    for fixture in impl["basins"]():
        cuts(*fixture)
