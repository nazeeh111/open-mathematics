"""Check all binary-matrix conditions and the Baxter example by geometry."""

from collections import Counter
from itertools import combinations, permutations

from profile_arrays import family, permutation, realize
from sharp_profiles import Array, analyze, decide


def need(test, *where):
    if not test:
        raise ArithmeticError(where)


def tiles(grids):
    return frozenset(
        (x + i * w, y + j * h, w, h)
        for x, y, w, h, c, r in grids
        for i in range(c)
        for j in range(r)
    )


def all_packings(W, H, a, b, n):
    """Independent exact search: begin a tile or a gap at the first free cell."""
    masks = []
    for i in range(W * H):
        y, x = divmod(i, W)
        opts = []
        for w, h in ((a, b), (b, a)):
            if x + w <= W and y + h <= H:
                mask = sum(((1 << w) - 1) << (i + t * W) for t in range(h))
                opts.append(((x, y, w, h), mask))
        masks.append(opts)
    out, history = set(), []

    def visit(free, gaps):
        if len(history) == n:
            need(free.bit_count() == gaps)
            out.add(frozenset(history))
            return
        first = free & -free
        for box, mask in masks[first.bit_length() - 1]:
            if free & mask == mask:
                history.append(box)
                visit(free ^ mask, gaps)
                history.pop()
        if gaps:
            visit(free ^ first, gaps - 1)

    visit((1 << (W * H)) - 1, W * H - n * a * b)
    return out


def matches_baxter(pi):
    """Look for the two forbidden patterns with middle positions adjacent."""
    for j in range(1, len(pi) - 2):
        for x in pi[:j]:
            for y in pi[j + 2:]:
                if pi[j] < y < x < pi[j + 1] or pi[j + 1] < x < y < pi[j]:
                    return False
    return True


def margins(d, e, X):
    U = e * X // d
    current = []
    used = [0] * d
    options = [tuple(int(i in choice) for i in range(d)) for choice in combinations(range(d), X)]

    def walk():
        if len(current) == e:
            yield tuple(current)
            return
        left = e - 1 - len(current)
        for row in options:
            if all(U - left <= c + z <= U for c, z in zip(used, row)):
                current.append(row)
                for i in range(d):
                    used[i] += row[i]
                yield from walk()
                for i in range(d):
                    used[i] -= row[i]
                current.pop()

    yield from walk()


def direct(W, H, plan, matrix):
    """Use consecutive physical dimensions only, with no crossing rule."""
    free = (1 << (W * H)) - 1
    heights = [0] * plan.d
    for row in matrix:
        x = 0
        for i, v in enumerate(row):
            if v:
                w, h = plan.a * plan.p, plan.b * plan.s
            else:
                w, h = plan.b * plan.q, plan.a * plan.r
            need(x + w <= W and heights[i] + h <= H)
            for y in range(heights[i], heights[i] + h):
                mask = ((1 << w) - 1) << (y * W + x)
                if free & mask != mask:
                    return None
                free ^= mask
            heights[i] += h
            x += w
        need(x == W)
    need(set(heights) == {H})
    return free


def gap_mask(gaps, W):
    out = 0
    for x, y, w, h in gaps:
        for j in range(h):
            m = ((1 << w) - 1) << ((y + j) * W + x)
            need(out & m == 0)
            out |= m
    return out


def check_all():
    stats = Counter()
    for d, e in ((2, 2), (3, 3), (4, 4), (4, 6), (6, 4), (3, 6), (6, 3)):
        b = max(d, e)
        a = b + 1
        for X in range(1, d):
            if e * X % d:
                continue
            W, H = b * d + X, b * e + e - e * X // d
            plan = analyze(W, H, a, b).packing
            need(isinstance(plan, Array) and (plan.d, plan.e, plan.X) == (d, e, X))
            observed = set()
            for matrix in margins(d, e, X):
                free = direct(W, H, plan, matrix)
                stats["matrices"] += 1
                try:
                    got = realize(plan, matrix)
                except ValueError:
                    need(free is None, plan, matrix)
                    stats["crossing conflicts"] += 1
                    continue
                need(free == gap_mask(got.gaps, W))
                stats["packings"] += 1
                stats["gaps"] += len(got.gaps)
                if d == e and X == 1:
                    observed.add(tiles(got.grids))
            if d == e and X == 1:
                layouts = all_packings(W, H, a, b, d * e)
                need(layouts == observed, d, len(observed), len(layouts))
                print("unrestricted", W, H, a, b, d * e, len(layouts), flush=True)
    print("matrix comparison", dict(stats), flush=True)


def check_family():
    counts = []
    seen = 0
    for h in range(2, 9):
        W, H, a, b, n = family(h)
        plan = analyze(W, H, a, b).packing
        need(isinstance(plan, Array))
        accepted = 0
        for pi in permutations(range(1, h + 1)):
            seen += 1
            good = matches_baxter(pi)
            try:
                out = realize(plan, permutation(pi))
            except ValueError:
                need(not good, h, pi)
                continue
            need(good, h, pi)
            accepted += 1
            need(sorted((y, w, z) for x, y, w, z in out.gaps)
                 == [(3 * a * j - 1, 2 * h + 1, 1) for j in range(1, h)])
        counts.append(accepted)
    need(counts == [2, 6, 22, 92, 422, 2074, 10754])
    print("permutations", seen, "accepted by order", counts, flush=True)
    for h in range(2, 17):
        W, H, a, b, n = family(h)
        plan = analyze(W, H, a, b).packing
        matrix = permutation(tuple(range(h, 0, -1)))
        got = realize(plan, matrix)
        need(tiles(got.grids) == frozenset(plan.tile(i) for i in range(n)))
        need(decide(W, H, a, b, n) and decide(W, H, a, b, n + 1) is False)
        if h <= 4:
            need(direct(W, H, plan, matrix) == gap_mask(got.gaps, W))
        for g in (3, 1 << 80):
            enlarged = analyze((W + 1) * g - 1, H * g + g // 2, g * a, g * b)
            need(enlarged.sharp and enlarged.value == n)
            for i in (0, n // 2, n - 1):
                need(enlarged.packing.tile(i) == tuple(g * v for v in plan.tile(i)))
    print("indexed layouts and scaled lifts passed", flush=True)


if __name__ == "__main__":
    check_all()
    check_family()
