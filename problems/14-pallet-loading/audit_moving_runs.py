"""Finite checks for Moving runs in pallet projections.

Use python3 -B audit_moving_runs.py in the manuscript directory, with
cyclic.py and width_threshold.py beside it or on PYTHONPATH.
The width paper supplies example placements. All stacks, phase changes,
vacancies, derivative bounds and the twelve horizontal records are recovered
or tested here. No call to a placement solver or to the paper build is needed.
"""

from bisect import bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from cyclic import Grid
from width_threshold import Plan


def board(beta, s, d, extra_periods=0):
    a = beta*s+1
    h = a-s
    assert beta >= 2 and s >= 1 and d >= h and extra_periods >= 0
    b = d*a+1
    q = (h+1)*(a-1)+(a*(s-1) if beta % 2 == 0 else 0)+a*extra_periods
    p = Plan(beta, s, d, q, False, a, b)
    assert p.W == q*b+1 and p.H == beta*b+(d+h)*a
    assert p.W % a == s and p.H < (beta+2)*b
    assert p.W*p.H-a*b*p.count == h*a-1 < b-1
    return p


def rectangles(p, flip_x=False, flip_y=False):
    grids = []
    for j in range(p.slots):
        g = p.grid_at(j)
        if g is None:
            continue
        x = p.W-g.x-g.w*g.columns if flip_x else g.x
        y = p.H-g.y-g.h*g.rows if flip_y else g.y
        grids.append(Grid(x, y, g.w, g.h, g.columns, g.rows))
    return grids


@dataclass(frozen=True)
class Column:
    left: int
    right: int
    word: str                  # horizontal phases in bottom-to-top order
    bands: tuple               # (bottom, vertical phase), ordered by height
    horizontal: tuple          # maximal occupied intervals
    vacant: tuple              # components of the vacant region

    def bit(self, y):
        return any(lo <= y < hi for lo, hi in self.horizontal)

    def sample(self, residue, b):
        return {y+(residue-y) % b for y, phase in self.bands}


class Sweep:
    """Sweep the grid rectangles independently, with no tile expansion."""

    def __init__(self, p, grids):
        cuts = defaultdict(list)
        total = x_count = 0
        for k, g in enumerate(grids):
            assert (g.w, g.h) in ((p.a, p.b), (p.b, p.a))
            assert g.columns > 0 and g.rows > 0
            assert 0 <= g.x < g.x+g.columns*g.w <= p.W
            assert 0 <= g.y < g.y+g.rows*g.h <= p.H
            cuts[g.x].append(k)
            cuts[g.x+g.columns*g.w].append(k)
            total += g.rows*g.columns
            if g.w == p.b:
                x_count += g.rows*g.columns
                assert g.x % p.b in (0, 1)
        assert total == p.count == p.W*p.H//(p.a*p.b)
        assert x_count == p.q*(p.d+p.h)
        assert total-x_count == p.beta*(p.W//p.a)+1
        self.cuts = sorted({0, p.W} | cuts.keys())
        self.columns = []
        active = set()
        for l, r in zip(self.cuts, self.cuts[1:]):
            active.symmetric_difference_update(cuts[l])
            top = 0
            horizontal, vacant, word, bands = [], [], [], []
            for g in sorted((grids[j] for j in active), key=lambda g: g.y):
                assert top <= g.y
                if top < g.y:
                    vacant.append((top, g.y))
                top = g.y+g.rows*g.h
                if g.h == p.a:
                    word.append("ED"[g.x % p.b]*g.rows)
                    if horizontal and horizontal[-1][1] == g.y:
                        horizontal[-1] = (horizontal[-1][0], top)
                    else:
                        horizontal.append((g.y, top))
                else:
                    bands.extend((g.y+j*p.b, g.x % p.a) for j in range(g.rows))
            if top < p.H:
                vacant.append((top, p.H))
            self.columns.append(Column(l, r, ''.join(word), tuple(bands),
                                       tuple(horizontal), tuple(vacant)))
        active.symmetric_difference_update(cuts[p.W])
        assert not active

    def at(self, x):
        c = self.columns[bisect_right(self.cuts, x)-1]
        assert c.left <= x < c.right
        return c

    def intersecting(self, left, right):
        return self.columns[bisect_right(self.cuts, left)-1:
                            bisect_right(self.cuts, right-1)]

    def assert_full_interval(self, left, right):
        c = self.at(left)
        assert all(not f.vacant and f.horizontal == c.horizontal
                   for f in self.intersecting(left, right))
        return c


def compare_words(before, after, old, new, length):
    changes = [i for i, (l, r) in enumerate(zip(before, after)) if l != r]
    start = changes[0]
    assert changes == list(range(start, start+length))
    assert before[start:start+length] == old*length
    assert after[start:start+length] == new*length
    return start


def track_probe_count(l, r, a):
    return r//a-l//a  # probes a-1, 2a-1, ... in [l,r)


def check_sweep(p, grids, tally):
    s, beta, a, b, h, d = p.s, p.beta, p.a, p.b, p.h, p.d
    N = h+d
    sw = Sweep(p, grids)
    marks = [c for c in sw.columns if c.vacant]
    assert len(marks) == 2*h-1
    advances, returns = marks[::2], marks[1::2]
    assert sw.at(0).word == "E"*N and sw.at(p.W-1).word == "D"*N
    assert all(len(c.word) == N and len(c.bands) == beta
               for c in sw.columns if not c.vacant)
    for l, r in zip(sw.columns, sw.columns[1:]):
        if not l.vacant and not r.vacant:
            assert l.word == r.word
    starts = []
    for j, c in enumerate(marks):
        x = c.left
        assert c.right == x+1 and x % b == 0
        before, after = sw.at(x-1), sw.at(x+1)
        assert not (before.vacant or after.vacant)
        vacancies = sum(t-l for l, t in c.vacant)
        if j % 2:
            assert x % a < s and vacancies == 1
            assert len(c.word) == N+d and len(c.bands) == beta-1
            compare_words(before.word, after.word, "D", "E", d)
        else:
            i = j//2+1
            assert x % a == a-i and vacancies == a-1
            assert len(c.word) == h-1 and len(c.bands) == beta+1
            starts.append(compare_words(before.word, after.word, "E", "D", d+1))
    assert sorted(starts) == list(range(h))
    ranks = set()
    for c in sw.intersecting(advances[0].right, advances[-1].left):
        if not c.vacant:
            [rank] = [k for k, (_, z) in enumerate(c.bands) if z > s]
            ranks.add(rank)
    [K] = ranks
    for c in returns:
        y = sw.at(c.left-1).bands[K][0]
        assert y == sw.at(c.right).bands[K][0]
    candidates = {}
    cores = ((K*b+(h-1)*a, (K+1)*b), (K*b+N*a, (K+1)*b+(d+1)*a))
    for lo, hi in cores:
        assert hi-lo == (d-h+1)*a+1
        assert track_probe_count(lo, hi, a) >= d-h+1
    for i in range(2, h):
        x = advances[i-1].left
        l = sw.assert_full_interval(x-(h-i)*b, x)
        r = sw.assert_full_interval(x+1, x+1+(i-1)*b)
        assert l.bands[:K]+l.bands[K+1:] == r.bands[:K]+r.bands[K+1:]
        assert l.bands[K][1] == a-i+1 and r.bands[K][1] == a-i
        ys = [l.bands[K][0], r.bands[K][0]]
        assert all((y-K*b) % a == 0 for y in ys)
        k, m = [(y-K*b)//a for y in ys]
        low, high = min(k, m), max(k, m)
        t = starts[i-1]
        assert low <= t <= high-d-1
        B = (K+1)*b+t*a
        T = B+a-1
        assert sw.at(x).vacant == ((B, T),)
        candidates[i] = (B, T) if k < m else (T, B)
        for c, level, letter in ((l, k, "D"), (r, m, "E")):
            w = c.word[low:t] if level == low else c.word[t+d+1:high]
            assert set(w) <= {letter}
        for lo, hi in cores:
            points = {lo, hi-1}
            for c in (l, r):
                points.update(y for interval in c.horizontal for y in interval if lo <= y < hi)
            assert all(l.bit(y) != r.bit(y) for y in points)
        # The row sample captured by a band changes index only when the
        # residue crosses the band's bottom residue. Include every change.
        residues = {0, b-1} | {y % b for y, _ in l.bands+r.bands}
        residues.add((K*b+N*a+b) % b)
        for z in residues:
            delta = l.sample(z, b) ^ r.sample(z, b)
            main = range(K*b+(z-K*b) % b, K*b+N*a+b, b)
            assert len(main) <= 3 and len(delta) == 2
            assert all(y in main for y in delta)
            tally['sample_classes'] += 1
        assert track_probe_count(x-(h-i)*b, x, a) >= d*(h-i)
        assert track_probe_count(x+1, x+1+(i-1)*b, a) >= d*(i-1)
        tally['internal_advances'] += 1
    all_edges = []
    for i in range(2, h-1):
        relevant = (candidates[i][1], candidates[i+1][0])
        all_edges.extend(relevant)
        start = advances[i-1].right
        end = advances[i].left
        width_needed = min(i-1, h-i-1)*b
        best = 0
        for y in relevant:
            span = 0
            for c in sw.intersecting(start, end):
                if c.vacant or c.bit(y-1) == c.bit(y):
                    span = 0
                    continue
                assert c.bit((y//a)*a-1) != c.bit((y//a+1)*a-1)
                span += min(end, c.right)-max(start, c.left)
                best = max(best, span)
        assert best >= width_needed
        tally['gaps'] += 1
    assert len(set(all_edges)) == len(all_edges)
    assert max(Counter(y//a for y in all_edges).values(), default=0) <= 2
    tally.update(packings=1, tiles=p.count, intervals=len(sw.columns))


def verify_rank_equation(tally):
    """All physically possible height equalities in the stated small range."""
    for beta, s in product(range(2, 8), range(1, 5)):
        a = beta*s+1
        h = a-s
        for d in (h, h+1, 2*h+1):
            b = d*a+1
            N = d+h
            lookup = {t*a+z*b: (t, z) for t in range(N) for z in range(beta+1)}
            assert len(lookup) == N*(beta+1)
            for advance in (True, False):
                count = h-1 if advance else N+d
                for t, z, e in product(range(count),
                                       range(beta+2 if advance else beta),
                                       range(a if advance else 2)):
                    match = lookup.get(t*a+z*b+e)
                    if match is None:
                        continue
                    tp, zp = match
                    if advance:
                        assert (e, tp) in ((0, t), (a-1, t+d+1))
                    else:
                        assert tp == t-d*e
                    tally['rank_equalities'] += 1


def walk_without_exposure(start, word, lows, highs):
    """Traverse arbitrary monochromatic jumps. A low edge is visible before
    upward D or after downward E. A high edge is visible after upward E
    or before downward D. Remove precisely those moves at named levels."""
    seen = set(start)
    todo = list(start)
    while todo:
        j = todo.pop()
        for k in range(len(word)+1):
            if k in seen:
                continue
            crossed = set(word[min(j, k):max(j, k)])
            if len(crossed) != 1:
                continue
            phase = crossed.pop()
            if phase == 'D' and ((j < k and j in lows) or (j > k and j in highs)):
                continue
            if phase == 'E' and ((j < k and k in highs) or (j > k and k in lows)):
                continue
            seen.add(k)
            todo.append(k)
    return seen


def verify_jumps(tally):
    """Exhaust local phase words and all ordinary walks, including detours
    and arbitrary changes of direction. No bound on the number of cuts."""
    for h in range(3, 9):
        for d in (h, h+1, h+3):
            N = h+d
            for u, other in product(range(h), product("ED", repeat=h-1)):
                w = ''.join(other)
                left = w[:u]+'D'*(d+1)+w[u:]
                for start in range(h+1):
                    if left[start:start+d] != 'D'*d:
                        continue
                    right = left[:start]+'E'*d+left[start+d:]
                    for v in range(h):
                        if u == v or right[v:v+d+1] != 'E'*(d+1):
                            continue
                        for high in (False, True):
                            target = v+d+1 if high else v
                            lows = {u} if high else {u, v}
                            highs = {target} if high else set()
                            source_levels = {k for k in range(u)
                                             if set(left[k:u]) == {'E'} and k not in lows}
                            dest_levels = {k for k in (range(target+1, N+1) if high else range(v))
                                           if set(right[min(k, target):max(k, target)]) == {'D'}
                                           and k not in lows}
                            if not source_levels or not dest_levels:
                                continue
                            during_return = walk_without_exposure(source_levels, left, lows, highs)
                            ends = walk_without_exposure(during_return, right, lows, highs)
                            assert not ends.intersection(dest_levels), (h, d, left, right, u, v)
                            kind = 'mixed' if high else ('low_up' if u < v else 'low_down')
                            tally['walk_'+kind] += len(source_levels)*len(dest_levels)


def verify_variation(tally):
    for h in range(2, 130):
        radii = [min(i-1, h-i) for i in range(2, h)]
        spans = [min(i-1, h-i-1) for i in range(2, h-1)]
        assert sum(spans) == (h-2)**2//4
        for L in range(1, h+1):
            assert sum(r >= L for r in radii) == max(0, h-2*L)
            assert sum(r >= L for r in spans) == max(0, h-2*L-1)
        for allowed in range(h+3):
            assert sum(sorted(radii, reverse=True)[allowed:]) == max(h-1-allowed, 0)**2//4
            tally['error_sums'] += 1
    for d in range(5):
        for coeff in product(range(-2, 3), repeat=d+1):
            values = [sum(c*z**k for k, c in enumerate(coeff)) for z in range(-8, 9)]
            signs = [(y > 0)-(y < 0) for y in values]
            assert sum(s != t for s, t in zip(signs, signs[1:])) <= 2*d
            tally['sign_traces'] += 1


def table(p, i):
    """The nine activated moving families, before sampling."""
    a, b, h, d, s = p.a, p.b, p.h, p.d, p.s
    M = 2*a-1
    X = (M*i-a)*b
    F = X+(M if i < s else a-1)*b
    Y = X+(2*i-1)*b
    Z = Y+b
    T = X+(a-1)*b+1 if i < s else F+1
    G = X+a*b if i < s else F
    u = h-i
    U = u*a+b
    return (
        (X, F, 0, (u-1)*a),
        (X, Y, (u-1)*a, u*a),
        (X+1, Y+1, U, U+d*a),
        (X+1, T, U+d*a, U+(d+1)*a),
        (X+1, T, U+(d+1)*a+b, p.H),
        (Y, Z, (u-1)*a, (u+d)*a),
        (Z, G, U-a, U+d*a),
        (T, F+1, U+d*a+b, p.H),
        (G, F, U-a+b, U+d*a+b),
    )


def verify_table(p, tally):
    assert p.beta == 2
    a, b, h, d, s = p.a, p.b, p.h, p.d, p.s
    G = rectangles(p)
    actual = Counter((g.x, g.x+g.columns*b, g.y, g.y+g.rows*a) for g in G if g.w == b)
    x0, xf = (a-1)*b, (2*a-1)*s*b-b
    assert xf == ((2*a-1)*s-a+a-1)*b
    expected = Counter([(0, x0, 0, s*a), (0, x0, s*a+2*b, p.H),
                        (xf+1, p.W, 2*b, p.H)])
    fits = defaultdict(set)
    fixed = {(0, 0), (4, 1), (7, 1)}
    M = 2*a-1
    for i in range(1, s+1):
        for family, (left, right, low, high) in enumerate(table(p, i)):
            assert 0 <= left <= right <= p.W and 0 <= low <= high <= p.H
            assert (right-left) % b == (high-low) % a == 0
            if left == right or low == high:
                continue
            expected[left, right, low, high] += 1
            for endpoint, value in enumerate((low, high)):
                # The only constant endpoints are 0 and H.
                slope = int((family, endpoint) not in fixed)
                fits[family, endpoint].add((value-slope*(h-i)*a, slope))
            for residue in (0, b-1):
                eps = int(left % b > residue)
                for j in range((left+b-1-residue)//b, (right+b-1-residue)//b):
                    k = (j+a-eps)//M
                    assert k == i
                    for endpoint, value in enumerate((low, high)):
                        if (family, endpoint) not in fixed:
                            c = value//a-(h-i)
                            assert h+c-(j+a-eps)//M == value//a
                            # Evaluate both integer comparisons without floors.
                            for t in (value//a-1, value//a):
                                assert (t*M >= (h+c)*M-j-a+eps) == (t >= value//a)
                    tally['active_layers'] += 1
    assert all(len(options) == 1 for options in fits.values())
    assert expected == actual, (p, actual-expected, expected-actual)
    tally['two_band_tables'] += 1


def verify_large(tally):
    for t in (2, 8, 16, 64, 256, 1024):
        h = 2**t
        p = board(2, h-1, h*h)
        assert p.q == 4*h*h-5*h and p.h == h
        X = p.q*(p.d+h)
        Y = p.count-X
        for coarse in (False, True):
            C = p.d-h+1 if coarse else (p.d-h+1)*p.a+1
            b = p.d if coarse else p.b
            unit = 1 if coarse else p.a
            F = (h-1)**2//4
            r_h = Fraction(2*C*F, unit*X)
            r_v = Fraction(2*b*F, unit*Y)
            assert abs(r_h-Fraction(1, 8)) < Fraction(1, h)
            assert abs(r_v-Fraction(1, 16)) < Fraction(1, h)
            tally['relative_bounds'] += 2
        p = board(h, h, h*h+1-h)
        assert p.h == h*h+1-h and min(p.W//p.b, p.H//p.b) >= h
        assert p.h-3 >= 2**t
        for ix in (0, p.count//2, p.count-1):
            g = p.tile_at(ix)
            assert 0 <= g.x <= p.W-g.w and 0 <= g.y <= p.H-g.h
            tally['indexed_tiles'] += 1


def audit():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    tally = Counter()
    verify_rank_equation(tally)
    verify_jumps(tally)
    verify_variation(tally)
    verify_large(tally)
    for beta, s in product(range(2, 8), range(1, 7)):
        h = beta*s+1-s
        for d, periods in ((h, 0), (h+1, 2), (h*h, 0)):
            p = board(beta, s, d, periods)
            for fx, fy in product((False, True), repeat=2):
                check_sweep(p, rectangles(p, fx, fy), tally)
            if beta == 2:
                verify_table(p, tally)
    for s in (9, 17, 31, 64):
        verify_table(board(2, s, (s+1)**2, 3), tally)
    for key in ('low_up', 'low_down', 'mixed'):
        assert tally['walk_'+key] > 0
    print('Moving runs finite checks')
    for k, v in sorted(tally.items()):
        print(k, v)


if __name__ == "__main__":
    audit()
