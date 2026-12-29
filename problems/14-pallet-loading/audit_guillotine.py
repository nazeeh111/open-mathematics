"""Small exhaustive check of the guillotine obstruction. No external solver."""
from functools import lru_cache
from math import inf
from profile_splits import verify, optimum, sampled
from profile_fifteen import enlarge, layout, limits
from audit_profile_splits import expand, projected


BOARD = (30, 13, 3, 5)
COUNTS = (10, 15)
GRIDS = layout(2, *COUNTS)


@lru_cache(None)
def best(w, h, l):
    """Maximum horizontal count with exactly l verticals and full cuts."""
    if l > (w//3)*(h//5):
        return -inf
    if l == 0:
        return (w//5)*(h//3)
    value = 0
    for i in range(1, w//2+1):
        value = max(value, joined((i, h), (w-i, h), l))
    for i in range(1, h//2+1):
        value = max(value, joined((w, i), (w, h-i), l))
    return value


def joined(one, two, l):
    return max(best(*one, r)+best(*two, l-r) for r in range(l+1))


def minimum_boxes(max_k, max_l):
    """Different state space. Form every minimal enclosing width-height
    pair for a slicing tree recursively by tile counts and Pareto pruning.
    """
    result = {(1, 0): {(5, 3)}, (0, 1): {(3, 5)}}
    for n in range(2, max_k+max_l+1):
        for k in range(max(0, n-max_l), min(max_k, n)+1):
            l = n-k
            options = set()
            for u in range(k+1):
                for v in range(l+1):
                    if not 0 < u+v < n:
                        continue
                    for a, b in result[u, v]:
                        for c, d in result[k-u, l-v]:
                            options.add((a+c, max(b, d)))
                            options.add((max(a, c), b+d))
            frontier = set()
            record = inf
            for x, y in sorted(options):
                if y < record:
                    frontier.add((x, y))
                    record = y
            result[k, l] = frontier
    return result


def family():
    checks = expanded = failures = 0
    for g in range(1, 7):
        board = 15*g, 13, 3, 5
        possible = projected(*board) if g <= 2 else None
        for l in range(10*g+1):
            limit = limits(g, l)
            assert sampled(*board, limit.sampled, l)
            assert not sampled(*board, limit.sampled+1, l)
            if g <= 3:
                assert limit.guillotine == best(15*g,13,l)
            for k in range(12*g+1):
                plan = layout(g,k,l)
                assert (plan is not None) == (k <= limit.feasible)
                assert (layout(g,k,l,guillotine=True) is not None) == (k <= limit.guillotine)
                d = 3*g+3
                lifted = enlarge(g,d,k,l)
                assert (lifted is None) == (plan is None)
                if lifted is not None:
                    assert verify(15*g*d+3*g,13*d+2,3*d,5*d+1,k,l,lifted)
                if possible is not None:
                    assert ((k,l) in possible) == (plan is not None), (g,k,l)
                if plan is not None:
                    assert verify(*board,k,l,plan)
                    expand(*board,k,l,plan)
                    expanded += 1
                    failures += k > limit.guillotine
                checks += 1
    print("Splits, expanded plans, nonslicing cases",checks,expanded,failures)
    g=2**1024+11
    for q in (1,g//2,g-1):
        k, l=12*g-9*q-5,10*q+5
        assert verify(15*g,13,3,5,k,l,layout(g,k,l))
        assert layout(g,k,l,guillotine=True) is None
        d = 3*g+3
        assert verify(15*g*d+3*g,13*d+2,3*d,5*d+1,k,l,enlarge(g,d,k,l))
    print("Large nonslicing plans checked at three indices on a",g.bit_length(),"bit parameter")


def main():
    W, H, a, b = BOARD
    k, l = COUNTS
    assert verify(*BOARD, k, l, GRIDS)
    assert sampled(*BOARD, k, l)
    assert optimum(*BOARD).total == 26
    cells = set()
    for x, y, u, v, nx, ny in GRIDS:
        for dx in range(nx*u):
            for dy in range(ny*v):
                assert (x+dx, y+dy) not in cells
                cells.add((x+dx, y+dy))
    assert len(cells) == 375
    vertical = [joined((i, H), (W-i, H), l) for i in range(1, W//2+1)]
    horizontal = [joined((W, j), (W, H-j), l) for j in range(1, H//2+1)]
    assert vertical == [8, 7, 8, 8, 9, 8, 8, 8, 8, 9, 8, 8, 8, 8, 9]
    assert horizontal == [6, 6, 9, -inf, 9, 6]
    assert best(W, H, l) == 9
    boxes = minimum_boxes(k, l)
    for u in range(k+1):
        for v in range(l+1):
            if not u+v:
                continue
            for x in range(1, W+1):
                for y in range(1, H+1):
                    exact = any(a <= x and b <= y for a, b in boxes[u, v])
                    assert (best(x, y, v) >= u) == exact
    least_w = min(x for x, y in boxes[k, l] if y <= H)
    least_h = min(y for x, y in boxes[k, l] if x <= W)
    print("Layout",BOARD,COUNTS,len(GRIDS),"grids",len(cells),"occupied cells")
    print("Vertical first cut",vertical)
    print("Horizontal first cut",horizontal)
    print("Best guillotine count",best(W,H,l),"horizontal with",l,"vertical")
    print("Least widths at H and heights at W for slicing the split",least_w,least_h)
    print("Independent box comparisons", ((k+1)*(l+1)-1)*W*H)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
    family()
