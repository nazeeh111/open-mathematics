"""Exact polynomial counts of grid-minimal layouts and partitions.

This is an exponential enumeration in K. It never expands an axis
proportionally to the added period counts or physical tile lengths.
Use baxter_grids.Plan for binary-time access to the canonical packing.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import pairwise, permutations, product
from math import comb

from baxter_grids import Grid, Plan


def orders(k):
    yield from permutations(range(1, k + 1))


def _axis(order, vertical):
    # At consecutive line indices, the two tags give residue classes for
    # the A and B grids. For Y the low member of a hole strip is Y_i-t.
    ans = [(0, 0)]
    for i in order:
        ans.extend(((i - 1, 1), (i, 0)) if vertical else ((i, 0), (i - 1, 1)))
    ans.append((len(order), 1))
    return ans


def _rectangles(alpha, beta):
    X = _axis(alpha, False)
    Y = _axis(beta, True)
    n = len(X) - 1
    opts = [[] for _ in range(n * n)]
    for k in (0, 1):
        widths = [
            (x, r) for x in range(n) for r in range(x + 1, n + 1) if X[x][k] == X[r][k]
        ]
        heights = [
            (y, z) for y in range(n) for z in range(y + 1, n + 1) if Y[y][k] == Y[z][k]
        ]
        for (x, r), (y, z) in product(widths, heights):
            bits = sum(((1 << (r - x)) - 1) << (v * n + x) for v in range(y, z))
            opts[x + y * n].append((bits, (x, y, r, z, k), (k, X[x][k], Y[y][k])))
    return opts


def _tilings(k, opts):
    """Each empty cell of a hole is an odd column in an odd row."""
    n = 2 * k + 1

    @lru_cache(None)
    def visit(mask, left):
        if not mask:
            return (((), ()),) if not left else ()
        if left <= 0 or mask.bit_count() < left:
            return ()
        choices = []
        at = (mask & -mask).bit_length() - 1
        for bits, box, mark in opts[at]:
            if mask & bits != bits:
                continue
            for tail, labels in visit(mask ^ bits, left - 1):
                key = dict(labels)
                key[mark] = key.get(mark, 0) | bits
                choices.append(((box,) + tail, tuple(sorted(key.items()))))
        return tuple(choices)

    full = (1 << (n * n)) - 1
    for gamma in orders(k):
        holes = sum(1 << (2 * j - 1 + (2 * i + 1) * n) for i, j in enumerate(gamma))
        for boxes, key in visit(full ^ holes, 3 * k + 1):
            yield gamma, boxes, key
    visit.cache_clear()


def partitions(alpha, beta):
    """All records for these two physical orders, ignoring available periods.

    Each result contains a hole pairing, a tuple of arrays on the finite
    arrangement, and a canonical layout key independent of lengths.
    Permutation labels start at 1. Hole j in gamma gives the column rank
    of the j-th missing row strip in bottom-to-top order.
    """
    alpha, beta = tuple(alpha), tuple(beta)
    k = len(alpha)
    allowed = list(range(1, k + 1))
    if not k or sorted(alpha) != allowed or sorted(beta) != allowed:
        raise ValueError("expected two permutations of 1 through K")
    yield from _tilings(k, _rectangles(alpha, beta))


def omega(order, Z, P):
    return sum((r - l) * Z // P for l, r in pairwise((0, *order, len(order) + 1)))


def pattern_counts(k):
    """A dictionary mapping (alpha,beta) to (layouts,partitions)."""
    if type(k) is not int or k < 1:
        raise ValueError("use a positive integer K")
    ans = {}
    for alpha, beta in product(orders(k), repeat=2):
        seen = set()
        g = 0
        for gamma, boxes, key in partitions(alpha, beta):
            seen.add((gamma, key))
            g += 1
        if g:
            ans[alpha, beta] = len(seen), g
    return ans


def polynomial(plan, patterns=None):
    """(i,j) maps to the layout and partition coefficients of
    binom(J+K+i,K) binom(L+K+j,K)."""
    if patterns is None:
        patterns = pattern_counts(plan.K)
    out = defaultdict(lambda: [0, 0])
    for (alpha, beta), (f, g) in patterns.items():
        if len(alpha) != plan.K or len(beta) != plan.K:
            raise ValueError("different K in the pattern list")
        pos = omega(alpha, plan.C, plan.P), omega(beta, plan.D, plan.P)
        out[pos][0] += f
        out[pos][1] += g
    return {p: tuple(v) for p, v in sorted(out.items())}


def counts(plan, patterns=None):
    """Count layouts and minimum partitions at the supplied period counts."""
    k = plan.K
    f = g = 0
    for (u, v), (x, y) in polynomial(plan, patterns).items():
        n = comb(plan.J + k + u, k) * comb(plan.L + k + v, k)
        f += x * n
        g += y * n
    return f, g


def _expand(order, Z, P, shift, units, extra, vertical):
    k = len(order)
    total = extra + omega(order, Z, P)
    vals = (total,) + (0,) * k if units is None else tuple(units)
    if (
        len(vals) != k + 1
        or any(type(x) is not int or x < 0 for x in vals)
        or sum(vals) != total
    ):
        raise ValueError("periods do not realize this order")
    levels = [0]
    z = 0
    for i, (l, r) in enumerate(pairwise((0, *order, k + 1))):
        z += ((r - l) * Z) % P + vals[i] * P
        if i < k:
            levels.extend((z - shift, z) if vertical else (z, z + shift))
    levels.append(z - shift if vertical else z + shift)
    return levels


def lift(plan, alpha, beta, boxes, columns=None, rows=None):
    """Lift a record from partitions to its physical arrays.

    columns and rows are the nonnegative lists in equation (gaps).
    The default assigns all residual periods to the first gap.
    """
    if len(alpha) != plan.K or len(beta) != plan.K:
        raise ValueError("different K in the order")
    X = _expand(alpha, plan.C, plan.P, plan.s, columns, plan.J, False)
    Y = _expand(beta, plan.D, plan.P, plan.t, rows, plan.L, True)
    return tuple(
        Grid(
            X[l],
            Y[d],
            X[r] - X[l],
            Y[u] - Y[d],
            *((plan.a, plan.b) if k == 0 else (plan.b, plan.a)),
        )
        for l, d, r, u, k in boxes
    )


if __name__ == "__main__":
    for k in (1, 2, 3, 4):
        # In the final example choose a large C/P and D/P to exhibit
        # the extra contribution of non-monotone axis orders.
        plan = Plan(k + 2, k + 3, k)
        patterns = pattern_counts(k)
        print(
            "K",
            k,
            "orders",
            len(patterns),
            "polynomial",
            polynomial(plan, patterns),
            "counts",
            counts(plan, patterns),
            flush=True,
        )
