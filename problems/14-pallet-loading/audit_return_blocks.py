"""Check the missing-rank and layer-block arguments against real layouts.

Run with python3 -B audit_return_blocks.py in the manuscript directory using
the modules imported by audit_moving_runs.py. All geometric checks operate on
a sweep of the actual grids, without expanding the tile lists.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product

from audit_moving_runs import Sweep, board, rectangles


def level(p, rank, y):
    k, rem = divmod(y-rank*p.b, p.a)
    assert rem == 0 and 0 <= k <= p.d+p.h
    return k


def side_window(sw, p, i, c, r, K, t, top):
    """Rank r measured from the chosen wall. Return two sample witnesses."""
    a, b, d, h = p.a, p.b, p.d, p.h
    x = c.left
    assert 1 <= i <= h-1 and x % b == 0 and c.right == x+1

    def bands(col):
        return (tuple((p.H-y-b, phase) for y, phase in reversed(col.bands))
                if top else col.bands)

    center = bands(c)
    yvac = p.H-c.vacant[0][1] if top else c.vacant[0][0]
    assert yvac == r*b+t*a
    for j, (y, _) in enumerate(center[:K-1]):
        assert level(p, j+int(y > yvac), y) <= h-1
    sides = (sw.at(x-1), sw.at(x+1))
    [which] = [n for n, f in enumerate(sides) if level(p, r, bands(f)[r][0]) >= t]
    high = sides[which]
    y = bands(high)[r][0]
    phase = x % a + int(which)
    assert all(z == phase for _, z in bands(high)[r:K])
    assert all(z == phase for _, z in bands(sides[1-which])[r+1:K])
    y2, _ = center[r]
    k2 = level(p, r+1, y2)
    assert y2 >= yvac+1
    assert (k2 >= d) if r == K-1 else (k2 <= h-1)
    left, right = (x+1, x+b) if which else (x-b+1, x)
    assert sw.assert_full_interval(left, right).horizontal == high.horizontal
    w = p.beta-r if top else r+1
    w2 = (p.beta-K if top else K+1) if r == K-1 else w
    if top:
        y, y2 = p.H-y, p.H-y2
    for stack, index, group in ((c, y2//a, w2), (high, y//a, w)):
        assert group*d <= index <= group*d+h
        assert stack.bit(index*a-1) != top
        assert stack.bit((index+1)*a-1) == top
    return (x//b, y2//a, w2), (x//b-1+which, y//a, w)


def check(p, fx, fy, tally):
    beta, s, h, a, b, d = p.beta, p.s, p.h, p.a, p.b, p.d
    assert p.q == (h+1)*(a-1)+(s-1)*a*(beta % 2 == 0)
    sw = Sweep(p, rectangles(p, fx, fy))
    marks = [c for c in sw.columns if c.vacant]
    advances, returns = marks[::2], marks[1::2]
    K0 = (beta-1)//2
    assert len(returns) == h-1
    [K] = [j for j, (_, z) in enumerate(sw.at(advances[0].right).bands) if z > s]
    assert min(K, beta-1-K) == K0
    top = K > K0
    counts = [0]*beta
    seen, order, chosen = {}, [], []
    spans = [[] for _ in range(s)]
    for i, c in enumerate(returns, 1):
        x = c.left
        assert x % b == 0 and c.right == x+1 and len(c.vacant) == 1
        [(gap, end)] = c.vacant
        assert end == gap+1
        before, after = sw.at(x-1), sw.at(x+1)
        assert len(before.bands) == len(after.bands) == beta
        assert before.bands[K] == after.bands[K] and before.bands[K][1] == a-i > s
        r = sum(y < gap for y, _ in c.bands)
        assert gap % a == r and r != K
        t = level(p, r, gap)
        assert t >= d
        all_ranks = {j+int(y > gap) for j, (y, _) in enumerate(c.bands)}
        assert all_ranks == set(range(beta))-{r}
        for j, (y, phase) in enumerate(c.bands):
            rank = j+int(y > gap)
            assert (y, phase) in (before.bands[rank], after.bands[rank])
        z = x % a
        assert z == counts[r]
        if beta % 2:
            assert z == (i-1)//(beta-1)
            assert x//b == a*i+z
            assert advances[i-1].left//b == (a-1)*i
        for j in range(beta):
            if j != K:
                assert before.bands[j][1] == counts[j]
                assert after.bands[j][1] == counts[j]+int(j == r)
        side = r > K
        rel = beta-1-r if side else r
        if side == top or beta % 2:
            suffix = counts[r+1:K] if r < K else counts[K+1:r]
            assert set(suffix) <= {z} or set(suffix) <= {z+1}
            assert advances[i].left-advances[i-1].left == (a-1)*b
        counts[r] += 1
        partial = counts[K+1:] if top else counts[:K]
        assert max(partial)-min(partial) <= 1
        order.append(r)
        if side == top:
            chosen.append(rel)
        if side == top or beta % 2:
            points = side_window(sw, p, i, c, rel, K0, 2*p.d+h-t if side else t, side)
            tally['checked_top' if side else 'checked_bottom'] += 1
            assert (z, side, rel) not in seen
            seen[z, side, rel] = points
            spans[z].extend((x//b-1, x//b))
            tally['boundary_pairs'] += 1
    assert counts == [s]*K+[0]+[s]*(beta-1-K)
    repeats = [(l, r) for l, r in zip(order, order[1:]) if (l < K) == (r < K)]
    assert len(repeats) == (s-1)*(beta % 2 == 0)
    assert all((l > K) != top for l, r in repeats)
    for z in range(s):
        block = chosen[K0*z:K0*(z+1)]
        assert sorted(block) == list(range(K0))
        peak = block.index(K0-1)
        assert block == sorted(block[:peak])+[K0-1]+sorted(block[peak+1:], reverse=True)
        tally['blocks'] += 1
    for left, right in zip(spans, spans[1:]):
        assert max(left) < min(right)
    chosen_groups = [(top, r) for r in range(K0)]
    if beta % 2:
        chosen_groups += [(True, r) for r in range(K0-1)]
    for residue in (0, 1):
        rows = [(seen[0, side, rank][residue][2], side, rank)
                for side, rank in chosen_groups]
        assert len({w for w, _, _ in rows}) == (beta-2 if beta % 2 else K0)
        selected = sorted(rows)[::1 if d >= h+2 else 2]
        assert all(a0*d+h < a1*d-1 for (a0, _, _), (a1, _, _) in zip(selected, selected[1:]))
        for z in range(s):
            for w, side, rank in selected:
                j, c, w0 = seen[z, side, rank][residue]
                assert w == w0 and w*d <= c <= w*d+h
                assert j in spans[z]
                if beta % 2:
                    assert z*((beta-1)*a+1)+a-1 <= j < (z+1)*((beta-1)*a+1)
                tally['cells_both_residues'] += 1
    tally.update(boards=1, returns=h-1, tiles=p.count)
    return seen


def valid_orders(K, s):
    """All complete side schedules allowed by the adjacent-phase condition."""
    @lru_cache(None)
    def visit(counts):
        if min(counts) == s:
            return 1
        total = 0
        for i, value in enumerate(counts):
            if value == s:
                continue
            if not (set(counts[i+1:]) <= {value} or set(counts[i+1:]) <= {value+1}):
                continue
            after = counts[:i]+(value+1,)+counts[i+1:]
            n = visit(after)
            if n:
                assert value == sum(counts)//K
                assert max(after)-min(after) <= 1
            total += n
        return total
    return visit((0,)*K)


def audit():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    tally = Counter()
    for beta, s in product(range(5, 13), (3, 4, 6, 8)):
        h = beta*s+1-s
        for d in (h, h+2, 2*h):
            p = board(beta, s, d)
            for fx, fy in product((False, True), repeat=2):
                check(p, fx, fy, tally)
    for K, s in product(range(1, 7), range(1, 6)):
        n = valid_orders(K, s)
        assert n == 2**((K-1)*s)
        tally['local_schedules'] += n
    for R, S in product(range(1, 6), repeat=2):
        for trace in combinations_with_replacement(range(R), R*S):
            for ranks in (trace, tuple(reversed(trace))):
                hits = {(i//R, r) for i, r in enumerate(ranks)}
                assert len(hits) <= R+S-1
                tally['monotone_traces'] += 1
    for t in (2, 7, 17, 64, 1024):
        s = 2**t
        p = board(2*s+1, s, 2*s*s+3)
        assert p.h == 2*s*s+1 and p.d == p.h+2
        assert min(p.W//p.b, p.H//p.b) >= s
        for k in (0, p.count//2, p.count-1):
            g = p.tile_at(k)
            assert 0 <= g.x <= p.W-g.w and 0 <= g.y <= p.H-g.h
            tally['indexed_tiles'] += 1
    print("Return phases and activated tracks")
    for k, v in sorted(tally.items()):
        print(k, v)


if __name__ == "__main__":
    audit()
