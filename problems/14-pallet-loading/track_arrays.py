"""Explicit construction for general rational dilation.

This is the large, direct expansion of an individual block in the article.
The decision test and the verifier do not import this module.
"""

from collections import Counter, defaultdict
from itertools import groupby, pairwise
from math import gcd


def base(k, s, h, op):
    """Construct the two end-window patterns. op is True for the plus sign."""
    if s == k * h:
        assert h == 1
        return [[(u, 0, u) for u in range(k)]]
    assert h < s <= (k - 1) * h
    out = [[] for _ in range(h)]
    cols = {}
    for x in range(h):
        present = [
            (u, c)
            for u in range(k)
            for c in range(h)
            if (not op and c <= u * h + x < c + s)
            or (op and not c <= u * h + x < c + k * h - s)
        ]
        if x == 0:
            cols = {p: i for i, p in enumerate(present)}
        else:
            (old,) = set(cols) - set(present)
            (new,) = set(present) - set(cols)
            cols[new] = cols.pop(old)
        for (u, c), q in cols.items():
            out[c].append((u, x, q))
    return list(map(sorted, out))


def lift(k, s, h, op, lower):
    """Move active colors backwards along vacancy transfers."""
    C = 1 + max(c for row in lower for _, _, c in row)
    out = [[] for _ in range(C)]
    pos = [(u, c) for u in range(k) for c in range(C)]
    holds = {}
    holes = {}
    for x in range(h):
        prev = {name: p for p, name in holes.items()}
        holes = {}
        for name, row in enumerate(lower):
            v, _z, c = row[x]
            u = k - 1 - v if op else v
            assert (u, c) not in holes
            holes[u, c] = name
        if not x:
            holds = {p: i for i, p in enumerate(p for p in pos if p not in holes)}
        else:
            dest = {p: prev[q] for p, q in holes.items() if p != prev[q]}
            assert all(p in holds for p in dest)
            holds = {dest.get(p, p): z for p, z in holds.items()}
        assert len(holds) == s
        for (u, c), q in holds.items():
            out[c].append((u, x, q))
    return list(map(sorted, out))


def check_array(k, s, h, op, a):
    assert len(a) == h
    rails = defaultdict(list)
    sizes = 0
    for l, row in enumerate(a):
        assert len(row) == s
        assert [(u, x) for u, x, z in row] == sorted({(u, x) for u, x, z in row})
        for u in (0, k - 1):
            seg = [(x, z) for v, x, z in row if u == v]
            assert len({z for x, z in seg}) <= 1
            assert [x for x, z in seg] == (
                list(range(len(seg)))
                if ((u == 0) == op)
                else list(range(h - len(seg), h))
            )
        for j, (u, x, z) in enumerate(row):
            rails[z].append((x, u, j, l))
            if j and row[j - 1][:2] == (u, x - 1):
                assert row[j - 1][2] == z
        active = set()
        for z, g in groupby(row, key=lambda p: p[2]):
            seq = list(g)
            assert seq[-1][:2] == (seq[0][0], seq[0][1] + len(seq) - 1)
            assert z not in active
            active.add(z)
            sizes += 1
    assert sizes == h + s - 1
    assert set(rails) == set(range(s))
    for z, seq in rails.items():
        seq.sort()
        assert [x for x, u, j, l in seq] == list(range(h))
        for (x, u, j, l), (y, v, t, m) in pairwise(seq):
            assert (v > u if op else v < u) or (
                v == u and (t == j + 1 if m == l else t >= j + 2)
            )
            assert u == v or l != m
    return a


def full(k, s, h, op=False):
    assert 0 < h < s and gcd(h, s) == 1
    if s <= (k - 1) * h or s == k * h:
        a = base(k, s, h, op)
    else:
        assert s < k * h
        a = lift(k, s, h, op, full(k, h, k * h - s, not op))
    return check_array(k, s, h, op, a)


def runs(k, d, g):
    """(word, track, round-run, word prefix, track prefix, length) of each incidence."""
    assert gcd(d, g) == 1 and 1 <= g < d
    T = k * d - g
    a = full(k, T, d, True)
    edges = []
    for c, row in enumerate(a):
        b = 0
        for w, seg in groupby(row, key=lambda p: p[2]):
            part = list(seg)
            ell, j, _ = part[0]
            edges.append((w, c, ell, j, b, len(part)))
            b += len(part)
    return edges


def rescale(k, s, h, d, g):
    """Round each endpoint simultaneously in lane and track order."""
    assert d <= s and g * s >= d * h and g < d
    mul = gcd(d, g)
    d //= mul
    g //= mul
    T = k * d - g
    adj = defaultdict(list)
    edges = runs(k, d, g)
    for w, c, l, j, b, n in edges:
        delta = s * (j - b) % d
        adj[w].append((T + c, delta))
        adj[T + c].append((w, -delta))
    values = {0: 0}
    seen = [0]
    for v in seen:
        for u, inc in adj[v]:
            p = (values[v] + inc) % d
            if u in values:
                assert values[u] == p
            else:
                values[u] = p
                seen.append(u)
    assert len(seen) == d + T
    words = [[] for _ in range(T)]
    tracks = [[] for _ in range(d)]
    for w, c, l, j, b, n in edges:
        J = (j * s + values[w]) // d
        B = (b * s + values[T + c]) // d
        m = ((j + n) * s + values[w]) // d - J
        assert m == ((b + n) * s + values[T + c]) // d - B > 0
        phase = l * s + J - B
        assert 0 <= phase <= s
        p = l * (s + 1) - phase
        words[w].append((J, p, m, c))
        tracks[c].append((B, l, p, J, m, w))
    return mul, list(map(sorted, words)), list(map(sorted, tracks))


def verify(k, s, h, words, tracks):
    """Check both edge orders using comparison lengths s+1, s+2."""
    f = (k - 1) * (s + 1) - h
    a = s + 1
    b = s + 2
    events = Counter()
    for w, seq in enumerate(words):
        j, p = 0, 0
        for J, P, n, c in seq:
            assert J == j and p <= P <= f
            j = J + n
            p = P
            events[P * a + J * b] += 1
            events[P * a + j * b] -= 1
        assert j == s
    for c, seq in enumerate(tracks):
        y = 0
        for B, l, p, j, m, w in seq:
            assert y <= p * a + j * b
            y = p * a + (j + m) * b
            assert (j, p, m, c) in words[w]
        assert y <= a * f + b * s
    level = 0
    for y in sorted(events):
        level += events[y]
        assert 0 <= level <= len(tracks)
    assert not level
    return True


def layered(k, s, h, d, g):
    """Yield the successive packet lists of a rescaled primitive block."""
    assert 1 <= g < d and gcd(d, g) == 1
    m, W, T = rescale(k, s, h, d, g)
    assert m == 1 and verify(k, s, h, W, T)
    nr = k * (s + 1) - h - 1
    layers = {0: 0}
    bases = {}
    todo = [0]
    for w in todo:
        for j, p, n, c in W[w]:
            l = (p + s) // (s + 1)
            if c in bases:
                assert layers[w] == bases[c] + l
                continue
            bases[c] = layers[w] - l
            for _, q, _, _, _, v in T[c]:
                if v in layers:
                    assert layers[v] == bases[c] + q
                else:
                    layers[v] = bases[c] + q
                    todo.append(v)
    assert len(bases) == d and len(todo) == len(W)
    jobs = defaultdict(list)
    for w, row in enumerate(W):
        jobs[layers[w]].append([p for _, p, n, c in row for _ in range(n)])
    # End effects of each resource track.
    ranges = defaultdict(list)
    final = Counter()
    for c, tr in enumerate(T):
        last = None
        for l in range(k):
            pieces = [(p + j, p + j + n) for b, o, p, j, n, w in tr if o == l]
            assert pieces and all(r == t for (q, r), (t, u) in pairwise(pieces))
            first, stop = pieces[0][0], pieces[-1][1]
            if l:
                assert first == last + 1
            last = stop
            ranges[bases[c] + l].append((first, stop))
        final[bases[c] + k - 1] += 1
    F = 0
    prev = None
    for L in sorted(jobs):
        future = [F] * nr
        for first, last in ranges[L]:
            for r in range(first):
                future[r] += 1
        if prev is not None:
            assert all(prev[r] <= future[r + 1] for r in range(nr - 1))
        order = [sorted(row, reverse=True) for row in zip(*jobs[L])]
        for P in zip(*order):
            assert all(x <= y for x, y in pairwise(P))
            long = {p + j for j, p in enumerate(P)}
            assert len(long) == s and max(long) < nr
            # Offsets with the long-packet indicators in increasing round order.
            lane = [(int(r in long), future[r]) for r in range(nr)]
            for r in long:
                future[r] += 1
            assert all(0 <= x <= d for x in future)
            assert all(x >= y for x, y in pairwise(future))
            yield lane
        prev = future
        F += final[L]
    assert F == d
