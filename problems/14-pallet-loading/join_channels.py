"""Constructive period-by-period join for two incident column words.

A letter is (orientation,phase), with orientation 0 for height a, width b.
Each transition is tested directly on the continuing physical bands.
"""

from collections import Counter, defaultdict
from itertools import groupby
from math import gcd


def projections(word):
    return tuple(tuple(p for typ, p in word if typ == k) for k in (0, 1))


def runs(word):
    return tuple(sum(1 for _ in groupby(w)) for w in projections(word))


def normal(w, d):
    # Delete a rightmost available homogeneous block, independently of the scan.
    while True:
        for i in range(len(w) - d, -1, -1):
            if w[i : i + d] == (w[i],) * d:
                w = w[:i] + w[i + d :]
                break
        else:
            return w


def core(word, a, b):
    A, B = projections(word)
    return normal(A, b), normal(B, a)


def height(word, a, b):
    return sum((a, b)[c] for c, p in word)


def records(w, a, b, x):
    """Absolute tiles meeting the interior of unit column x."""
    y = 0
    ans = []
    for k, p in w:
        width, z = (b, a)[k], (a, b)[k]
        assert 0 <= p < width
        u = x - (x - p) % width
        ans.append((u, y, width, z))
        y += z
    return ans


def physical_cut(x, old, new, a, b):
    """Use physical endpoints only, with no dependence on the constructed route."""
    L = records(old, a, b, x - 1)
    R = records(new, a, b, x)
    H = height(old, a, b)
    assert H == height(new, a, b)
    through = [t for t in L if t[0] + t[2] > x]
    assert through == [t for t in R if t[0] < x], (x, old, new, through)
    y = 0
    transfers = units = 0
    for t in through + [None]:
        top = t[1] if t else H
        if top > y:
            m = Counter(l[2] for l in L if y <= l[1] < top)
            n = Counter(l[2] for l in R if y <= l[1] < top)
            d = n[b] - m[b]
            assert d % b == 0 and (n[a] - m[a]) * b == -a * d
            transfers += d != 0
            units += abs(d // b)
        if t:
            y = t[1] + t[3]
    return transfers, units


def run_catalog(seq):
    out = []
    for ph, g in groupby(seq):
        out.append((ph, len(tuple(g))))
    return out


def one_side(word, a, b, start, step, stats):
    """Start at unit column start. step is +1 from left and -1 from right."""
    assert gcd(a, b) == 1 and a != b and step in (-1, 1)
    P = a * b
    A, B = projections(word)
    cat = (run_catalog(A), run_catalog(B[::-1]))
    ra, rb = map(len, cat)
    times = defaultdict(list)

    def event(period, alpha, beta, data):
        # The first cut is start+1 going right, and start going left.
        first = start + (step == 1) + (period - 1) * P * step
        c = alpha + b * ((beta - alpha) * pow(b, -1, a) % a)
        x = first + step * ((step * (c - first)) % P)
        assert x % b == alpha and x % a == beta
        times[x].append(data)

    # Enumerate all run pairs. Equal-period operations use disjoint runs.
    for i, (p, n) in enumerate(cat[0], 1):
        for j, (q, m) in enumerate(cat[1], 1):
            event(i + j - 1, p, q, (2, i, j))
        event(i + rb, p, 0, (0, i, n))
    for j, (p, n) in enumerate(cat[1], 1):
        event(j + ra, 0, p, (1, j, n))
    tags = []
    for runs0 in cat:
        tags.append([i for i, (p, n) in enumerate(runs0, 1) for k in range(n)])
    tags[1].reverse()
    index = [0, 0]
    remaining = []
    for k, p in word:
        remaining.append((k, tags[k][index[k]], p))
        index[k] += 1
    reduced = [[], []]
    count = [0, 0]
    number = 0

    def outer(k):
        return [(k, r) for r in reduced[k]] + [(1 - k, 0)] * ((a, b)[k] * count[k])

    def current():
        return tuple(outer(0) + [(k, p) for k, i, p in remaining] + outer(1)[::-1])

    assert current() == tuple(word)
    events = []
    for x in sorted(times, reverse=step < 0):
        old = current()
        # Prefer scans first to test independence at coincident clock times.
        paid = 0
        for typ, i, j in sorted(times[x]):
            if typ == 2:
                before = [k for k, t in enumerate(remaining) if t[:2] == (1, j)]
                after = [k for k, t in enumerate(remaining) if t[:2] == (0, i)]
                assert before and after
                left = before[0]
                right = after[-1] + 1
                if left >= right:
                    continue
                middle = remaining[left:right]
                assert all(t[:2] in ((0, i), (1, j)) for t in middle)
                remaining[left:right] = sorted(middle, key=lambda t: t[0])
                stats["active pair rectangles"] += 1
                continue
            n = j
            group = remaining[:n] if typ == 0 else remaining[-n:][::-1]
            assert len(group) == n and all(t[:2] == (typ, i) for t in group)
            if typ == 0:
                del remaining[:n]
            else:
                del remaining[-n:]
            p = group[0][2]
            h = 0
            while reduced[typ] and reduced[typ][-1] == p:
                h += 1
                reduced[typ].pop()
            d, r = divmod(h + n, (b, a)[typ])
            if h and count[typ]:
                stats["previously separated equal phases"] += 1
            if d > 1:
                stats["bulk deletions"] += 1
            count[typ] += d
            reduced[typ].extend([p] * r)
            paid += d > 0
            number += d
            stats["scans"] += 1
        new = current()
        if old != new:
            ch, u = (
                physical_cut(x, old, new, a, b)
                if step == 1
                else physical_cut(x, new, old, a, b)
            )
            assert ch <= paid
            events.append((x, old, new))
        if len(times[x]) >= 2:
            stats["simultaneous batches"] += 1
    assert not remaining
    assert (tuple(reduced[0]), tuple(reduced[1][::-1])) == core(tuple(word), a, b)
    assert number == sum(count) and number <= height(word, a, b) // P
    return current(), events, number


def join(left, right, a, b, L, R, stats=None, expand=False):
    """Keep the prescribed words at columns L and R, inclusive."""
    stats = Counter() if stats is None else stats
    P = a * b
    H = height(left, a, b)
    q = H // P
    assert H == height(right, a, b) and core(left, a, b) == core(right, a, b)
    l = sum(runs(left))
    r = sum(runs(right))
    assert R - L >= (l + r + 1) * P
    X, starts, s = one_side(left, a, b, L, 1, stats)
    Y, ends, t = one_side(right, a, b, R, -1, stats)
    assert s == t
    A, B = core(left, a, b)
    m = len(A)
    n = len(B)
    assert X[:m] == Y[:m] and X[len(X) - n :] == Y[len(Y) - n :]
    for w in (X, Y):
        spare = w[m : len(w) - n]
        assert all(ph == 0 for c, ph in spare) and height(spare, a, b) == s * P
    z = ((L + l * P) // P + 1) * P
    assert L + l * P < z <= R - r * P
    events = starts + ([(z, X, Y)] if X != Y else []) + [(c, v, u) for c, u, v in ends[::-1]]
    last = L
    old = left
    transfers = 0
    loc = 0
    for x, u, v in events:
        assert last < x <= R and old == u
        k, w = physical_cut(x, u, v, a, b)
        if x == z:
            assert k <= 1
        loc += k
        transfers += w
        last = x
        old = v
    assert old == right and loc <= 2 * s + int(s > 0)
    assert loc <= 2 * q + int(q > 0)
    stats["joins"] += 1
    stats["transfer gaps"] += loc
    stats["height-P changes"] += transfers
    stats["direct conversions"] += int(X != Y)
    if expand:
        # Reconstruct every physical tile, including both overhanging endpoints.
        placement = set()
        active = left
        k = 0
        for x in range(L, R + 1):
            if k < len(events) and x == events[k][0]:
                active = events[k][2]
                k += 1
            placement.update(records(active, a, b, x))
        events2 = []
        used = 0
        for x, y, w, h in placement:
            assert (w, h) in ((a, b), (b, a)) and 0 <= y < y + h <= H
            l1, h1 = max(x, L), min(x + w, R + 1)
            assert l1 < h1
            used += (h1 - l1) * h
            events2.extend(((l1, 1, y, y + h), (h1, 0, y, y + h)))
        live = []
        for x, k, y, t in sorted(events2):
            if k:
                assert all(t <= i or j <= y for i, j in live)
                live.append((y, t))
            else:
                live.remove((y, t))
        assert not live and used == H * (R - L + 1)
        stats["physical tiles"] += len(placement)
    return events
