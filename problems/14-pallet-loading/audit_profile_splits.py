"""Independent exact finite oracles and stress cases. Python 3.10+, no packages."""
from collections import Counter
from functools import lru_cache
from random import Random

import profile_splits as case


def brute_triangle(W, a, b):
    P, R = W//b, W//a
    return all(R*i+P*j <= P*R
               for i in range(P+1) for j in range((W-b*i)//a+1))


def maxima(H, a, b, n, cap=None):
    """Max horizontal profile sum at each vertical sum, no hulls."""
    unit = [(H-b*i)//a for i in range(H//b+1)]
    if cap is not None:
        unit = unit[:cap+1]
    best = [0]
    for _ in range(n):
        nxt = [-1]*(len(best)+len(unit)-1)
        for i, x in enumerate(best):
            for j, y in enumerate(unit):
                nxt[i+j] = max(nxt[i+j], x+y)
        best = nxt
    return best


def check_parts(parts, H, a, b, n, x, y):
    assert 1 <= len(parts) <= 3
    assert all(min(i, j) >= 0 and c > 0 and b*i+a*j <= H for i, j, c in parts)
    assert (sum(c for i, j, c in parts), sum(i*c for i, j, c in parts),
            sum(j*c for i, j, c in parts)) == (n, x, y)


def check_profiles():
    checks = Counter()
    for H in range(27):
        for a in range(1, 8):
            for b in range(a+1, 10):
                points = case.hull(H, a, b)
                values = [(i, (H-b*i)//a) for i in range(H//b+1)]
                assert points[0] == values[0] and points[-1] == values[-1]
                for (x, y), (u, v) in zip(points, points[1:]):
                    tight = [(s, t) for s, t in values if (t-y)*(u-x) >= (v-y)*(s-x)]
                    assert tight[0] == (x, y) and tight[-1] == (u, v)
                    assert all((t-y)*(u-x) == (v-y)*(s-x) for s, t in tight)
                for n in (1, 2, 4, 7):
                    for x, bound in enumerate(maxima(H, a, b, n)):
                        for y in {0, bound//2, bound, bound+1}:
                            parts = case.decompose(H, a, b, n, x, y)
                            assert (parts is not None) == (y <= bound)
                            if parts is not None:
                                check_parts(parts, H, a, b, n, x, y)
                                checks[len(parts)] += 1
                            else:
                                checks[0] += 1
    print("profile sums by number of terms (zero means rejected)", sorted(checks.items()))


def projected(W, H, a, b):
    """Enumerate all integer-start interval schedules on a single axis.

    A bit at k*stride+l means that this many horizontal and vertical
    jobs can be scheduled. Every real packing floors to one such schedule.
    Width is tested using the actual tile dimensions.
    """
    stride = W//a*(H//b)+1

    @lru_cache(None)
    def place(room, hs, vs):
        if not room:
            return 1
        result = 0
        avail = W-b*sum(hs)-a*sum(vs)
        for h in range((avail//b if room >= a else 0)+1):
            for v in range(((avail-h*b)//a if room >= b else 0)+1):
                nxt = place(room-1, (hs+(h,))[1:], (vs+(v,))[1:])
                result |= nxt << (stride*h+v)
        return result

    mask = place(H, (0,)*(a-1), (0,)*(b-1))
    out = set()
    while mask:
        bit = mask & -mask
        out.add(divmod(bit.bit_length()-1, stride))
        mask ^= bit
    place.cache_clear()
    return out


def expand(W, H, a, b, k, l, grids):
    """Independent cell expansion on the bounded instances."""
    occupied = set()
    found = Counter()
    for x, y, u, v, c, d in grids:
        assert (u, v) in ((a, b), (b, a))
        assert x >= 0 and y >= 0 and c > 0 and d > 0
        assert x+c*u <= W and y+d*v <= H
        for i in range(c*u):
            for j in range(d*v):
                pt = (x+i, y+j)
                assert pt not in occupied
                occupied.add(pt)
        found[u] += c*d
    assert (found[b], found[a]) == (k, l)


def check_boards():
    checks = Counter()
    for a in range(1, 5):
        for b in range(a+1, 7):
            for W in range(b, 15):
                triangle = brute_triangle(W, a, b)
                P, R = W//b, W//a
                if not triangle:
                    try:
                        case.optimum(W, b, a, b)
                    except ValueError:
                        checks["outside"] += 1
                        continue
                    raise AssertionError((W, a, b))
                for H in range(b, 13):
                    board = W, H, a, b
                    reach = projected(*board)
                    opt = case.optimum(*board)
                    top = max(k+l for k, l in reach)
                    assert opt.total == top
                    expected = sorted(k for k, l in reach if k+l == top)
                    assert [opt.at(i) for i in range(opt.size)] == expected
                    checks["boards"] += 1
                    checks["progression"] += len(expected)
                    first = maxima(H, a, b, P)
                    second = maxima(H, a, b, R)
                    for k in range(P*(H//a)+1):
                        for l in range(R*(H//b)+1):
                            # Two independent height convolutions test the
                            # ceilings against integer profiles.
                            sampled = (first[-(-P*l//R)] >= k and
                                       second[l] >= -(-R*k//P))
                            assert sampled == case.sampled(*board, k, l)
                            assert sampled or (k, l) not in reach
                            checks["profiletests"] += 1
                            if k+l == top:
                                assert sampled == (k in expected)
                            if R % P not in (0, 1, P-1) and k+l != top:
                                if k % opt.p or l % opt.r:
                                    continue
                                boxes = case.prescribed(*board, k, l)
                                assert (boxes is not None) == ((k, l) in reach) == sampled
                                if boxes is not None:
                                    assert len(boxes) <= 6
                                    expand(*board, k, l, boxes)
                                checks["divisible counts"] += 1
                                continue
                            boxes = case.prescribed(*board, k, l)
                            assert (boxes is not None) == ((k, l) in reach), (board, k, l)
                            checks["decisions"] += 1
                            if boxes is not None:
                                assert case.verify(*board, k, l, boxes)
                                expand(*board, k, l, boxes)
                                checks["witnesses"] += 1
                                assert len(boxes) <= (4 if k+l == top else 7)
                            if not R % P:
                                assert sampled == (boxes is not None)
                            elif sampled and boxes is None:
                                checks["false"] += 1
    print("small board checks", sorted(checks.items()))


def check_complement():
    # Additional examples with R=mP-1 begin beyond the small-board box.
    checks = Counter()
    for W, a, b, heights in [(15, 3, 5, range(5, 16)), (21, 4, 7, [9, 14]),
                             (28, 4, 7, [14, 21]), (24, 3, 8, [12, 16])]:
        P, R = W//b, W//a
        assert P > 2 and R % P == P-1 and brute_triangle(W, a, b)
        for H in heights:
            reach = projected(W, H, a, b)
            checks["boards"] += 1
            for k in range(P*(H//a)+1):
                for l in range(R*(H//b)+1):
                    plan = case.prescribed(W, H, a, b, k, l)
                    assert (plan is not None) == ((k,l) in reach), (W,H,a,b,k,l)
                    checks["pairs"] += 1
                    if plan is not None:
                        assert case.verify(W,H,a,b,k,l,plan) and len(plan) <= 7
                        expand(W,H,a,b,k,l,plan)
                        checks["layouts"] += 1
    print("complementary widths",sorted(checks.items()))


def check_rows():
    # Full search over q and all height distributions in medium instances.
    rng = Random(271828)
    checks = Counter()
    for idx in range(900):
        sign = 1 if idx < 450 else -1
        P = rng.randrange(2 if sign==1 else 3, 10)
        m = rng.randrange(1 if sign==1 else 2, 6)
        d = rng.randrange(1, 10)
        a = d*(P-1)+rng.randrange(1, P+10)
        b = m*a+sign*d
        R = m*P+sign
        W = max(b*P, a*R)
        H = b*rng.randrange(1, 20)+rng.randrange(b)
        assert brute_triangle(W, a, b) and W//b == P and W//a == R
        l = rng.randrange(R*(H//b)+1)
        limits = {}
        if sign == 1:
            for q in range(l//R+1):
                maximum = maxima(H-q*b, a, b, P)
                x = -((R*q-l)//m)
                limits[q] = maximum[x] if x < len(maximum) else -1
        else:
            for q in range(-(-l//R), H//b+1):
                maximum = maxima(H, a, b, P, cap=q)
                x = -((-q-l)//m)
                limits[-q] = maximum[x] if x < len(maximum) else -1
        best = max(limits.values())
        choices = case._candidates(P, R, H, a, b, l)
        assert best == max(limits[q] for q in choices)
        checks["bounds" if sign == -1 else "layers"] += len(limits)
        checks["two"] += len(choices) == 2
        checks["second needed " + str(sign)] += limits[choices[0]] < best
        for k in {max(0, best), best+1}:
            grids = case.prescribed(W, H, a, b, k, l)
            assert (grids is not None) == (k <= best)
            if grids is not None:
                assert case.verify(W, H, a, b, k, l, grids)
    print("candidate layer counts", sorted(checks.items()))


def check_examples():
    board = 43, 59, 7, 10
    face = case.optimum(*board)
    assert face.total == 34 and [face.at(i) for i in range(face.size)] == [4, 10, 16, 22, 28]
    assert not face.grids(11)
    assert len(face.grids(10)) == 4
    for H, k, l, necessary in [(20, 10, 4, 0), (9, 3, 4, 1)]:
        assert case._candidates(3, 4, H, 4, 5, l) == ((1, 0) if H == 20 else (1,))
        for q in (0, 1):
            boxes = case._with_layers(16, H, 4, 5, k, l, q)
            assert (boxes is not None) == (q == necessary)
    assert case._candidates(4, 7, 21, 4, 7, 14) == (-2, -3)
    assert case._with_layers(28, 21, 4, 7, 5, 14, -2) is None
    assert case.verify(28, 21, 4, 7, 5, 14, case._with_layers(28, 21, 4, 7, 5, 14, -3))
    checks = 0
    for t in range(1, 15):
        board = 9, 12*t, 3, 4
        for l in range(9*t+1):
            q, j = divmod(l, 9)
            truth = 8*(t-q)-(0, 2, 3, 4, 5, 6, 6, 7, 8)[j]
            before = truth+int(j in (3, 4))
            for k in {truth, truth+1, before+1}:
                assert case.sampled(*board, k, l) == (k <= before)
                assert (case.prescribed(*board, k, l) is not None) == (k <= truth)
                checks += 1
    print("frontier checks for 9 by 12t", checks)


def stress():
    g, d = (1 << 521)+1, (1 << 389)+3
    board = 6*g, 6*d, 2, 3
    opt = case.optimum(*board)
    assert opt.size == g*d+1 and opt.total == 6*g*d
    for i in (0, 1, opt.size//3, opt.size-1):
        k = opt.at(i)
        assert case.verify(*board, k, opt.total-k, opt.grids(k))
    P, m, q = (1 << 1024)+11, (1 << 331)+9, (1 << 511)+3
    R = m*P+1
    a = P+1
    b = m*a+1
    board = a*R, b*(q+1)+a, a, b
    target = P-1, R*q+1
    grids = case.prescribed(*board, *target)
    assert case.verify(*board, *target, grids)
    assert not case.verify(*board, *target, grids+grids)
    first = grids[0]
    for enlarged in ([first._replace(x=-1)], [first._replace(rows=0)],
                     [first._replace(width=0)], [first._replace(rows=True)],
                     [first._replace(columns=first.columns+1)], [first]*9, []):
        assert not case.verify(*board, *target, enlarged)
    # A large one-less case with two non-unit capacities.
    R2 = m*P-1
    b2 = m*a-1
    minus = max(b2*P, a*R2), b2*(q+1)+a, a, b2
    pair = P-1, R2*q+1
    assert case.verify(*minus, *pair, case.prescribed(*minus, *pair))
    # Large determinant and a long Euclidean chain exercise distinct paths.
    H, n = (1 << 509)+5, (1 << 257)+1
    x, y = H*n//13, H*n//17
    parts = case.decompose(H, 3, 5, n, x, y)
    check_parts(parts, H, 3, 5, n, x, y)
    a, b = 1, 2
    for _ in range(1050):
        a, b = b, a+b
    folded = case.hull(a*b+1, a, b)
    assert folded[0] == (0, b) and folded[-1] == (a, 0)
    print("large-bit plans", opt.size.bit_length(), "bits of progression size,",
          max(board).bit_length(), "bits in a wall,", len(grids), "grids, malformed plans rejected")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_examples()
    stress()
    check_rows()
    check_complement()
    check_profiles()
    check_boards()
    print("All checks passed.")
