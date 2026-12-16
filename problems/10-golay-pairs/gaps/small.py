#!/usr/bin/env python3
"""All normalized agreement sets with one through five missing sites.

The integer B gives the occupied sites in the upper half, with its low
bit at m. Output contains upper bounds by induction and actual signs.
All polynomial operations in this file are over GF(2).
"""
import argparse
from collections import Counter
import json
from outer import bits, edges, insert, row, forms, pack, Front, step, FRONT, START


def reverse(v, n):
    assert v.bit_length() <= n
    return int(format(v, "0%db" % n)[::-1], 2)


def mul(a, b):
    r = 0
    for j in bits(b):
        r ^= a << j
    return r


def reduce_by(a, b):
    assert b
    q = 0
    while a.bit_length() >= b.bit_length():
        k = a.bit_length()-b.bit_length()
        a ^= b << k
        q |= 1 << k
    return q, a


def inverse(a, b):
    p, q = 1, 0
    old = b
    while b:
        c, r = reduce_by(a, b)
        a, b, p, q = b, r, q, p ^ mul(c, q)
    return reduce_by(p, old)[1] if a == 1 else None


def period(B):
    y = B.bit_length()
    change = reverse(B, y) | (B << y)
    delta = change ^ (change << 1)
    n, t = 1, 2
    while t != 1:
        t = reduce_by(t << 1, delta)[1]
        n += 1
    assert not reduce_by((1 << (2*n)) | 1, mul(delta, delta))[1]
    assert 2*n >= 4*y
    return 2*n


def mask(m, B):
    y = B.bit_length()
    assert m > y > 0
    return ((1 << m)-1) ^ (reverse(B, y) << (m-y)) ^ (B << m)


def partitions(m, B):
    """The two colours are ordered by putting the origin in the first."""
    s = mask(m, B)
    d = s.bit_length()
    t = reverse(s, d)
    if m % 2:
        inv = inverse(t, s)
        if inv is None:
            return
        a = reduce_by(inv << (d-1), s)[1]
        if a & ~s:
            return
        if not a & 1:
            a ^= s
        b = s ^ a
        assert mul(a, reverse(a, d)) ^ mul(b, reverse(b, d)) == 1 << (d-1)
        yield a, b
        return
    g, h = s, t
    while h:
        g, h = h, reduce_by(g, h)[1]
    q, r = reduce_by(s, g)
    assert not r
    n = g.bit_length()
    assert n >= 2 and not (n % 2 and (g >> (n//2)) & 1)
    for lo in range(1, 1 << ((n+1)//2), 2):
        word = lo ^ reverse((lo ^ g) & ((1 << (n//2))-1), n)
        assert word ^ reverse(word, n) == g
        a = mul(q, word)
        if a & ~s:
            continue
        b = s ^ a
        assert mul(a, reverse(a, d)) == mul(b, reverse(b, d))
        yield a, b


def substitute(rows, expr, rhs):
    pivot = expr & -expr
    for terms in rows:
        t = Counter()
        for v, c in terms:
            if v & pivot:
                v ^= expr
                if rhs:
                    c = -c
            t[v] += c
        yield [(v, c) for v, c in t.items() if c]


def branch(rows, available):
    """Solve character sums. A branch always removes a variable."""
    best, force = None, None
    for terms in rows:
        free = [(v, c) for v, c in terms if v]
        fixed = sum(c for v, c in terms if not v)
        bound = sum(abs(c) for _, c in free)
        if abs(fixed) > bound:
            return
        if not free:
            continue
        total = sum(c for _, c in terms)
        if total % 2:
            return
        u = 0
        for v, c in free:
            if c % 2:
                u ^= v
        bit = (total//2) % 2
        if u:
            force = u, bit
        elif bit:
            return
        if abs(fixed) == bound:
            v, c = free[0]
            force = v, int(fixed*c > 0)
        if best is None or len(free) < len(best):
            best = free
    if best is None:
        z = available
        while True:
            yield z
            if not z:
                break
            z = (z-1) & available
        return
    choices = [force] if force else [(best[0][0], e) for e in (0, 1)]
    for u, bit in choices:
        pivot = u & -u
        assert pivot & available
        for z in branch(list(substitute(rows, u, bit)), available ^ pivot):
            yield z ^ (pivot if ((z & u).bit_count() % 2) != bit else 0)


def finite(m, B, a, b):
    p = {}
    end = (a | b).bit_length()-1
    if not insert((row(a, b, d) for d in range(1, end+1)), p):
        return
    signs = forms(p, {i: i for i in bits(a | b)})
    rows = []
    for d in range(1, end+1):
        r = Counter()
        for i in bits(edges(a, b, d)):
            v = signs[i] ^ signs[i+d]
            r[v >> 1] += 1-2*(v & 1)
        if r:
            rows.append([(v, c) for v, c in r.items() if c])
    free = m-len(p)
    for z in branch(rows, (1 << free)-1):
        x, y = reconstruct(m, B, a, signs, z)
        yield x, y
        yield y, x


def reconstruct(m, B, a, signs, z):
    n = 2*m
    x, y = [0]*n, [0]*n
    for i, v in signs.items():
        t = 1-2*((v & (2*z+1)).bit_count() % 2)
        x[i] = y[i] = t
        x[n-1-i] = -t if (a >> i) & 1 else t
        y[n-1-i] = -x[n-1-i]
    assert set(x+y) <= {-1, 1}
    assert sum(1 << i for i in range(n) if x[i] == y[i]) == mask(m, B)
    assert all(sum(x[i]*x[i+d]+y[i]*y[i+d] for i in range(n-d)) == 0
               for d in range(1, n))
    return tuple(''.join('+' if t == 1 else '-' for t in v) for v in (x, y))


def expand(v, w, k):
    """Template at k=5. Extend the periodic prefix to k blocks."""
    assert k >= 5
    a = v & ((1 << w)-1)
    return (v << ((k-5)*w)) | (a * (((1 << ((k-5)*w))-1)//((1 << w)-1)))


def regular(m, w, a, b, B):
    """The compressed agreement set has bit one on the retained a sites."""
    t = a | reverse(b, 2*m)
    h = (t ^ (t+1)).bit_length()-1
    if m % h or t ^ (t << h) != (1 << (2*m))-1:
        return None
    assert w % (2*h) == 0 and m > h and not m % 2
    short = sum(1 << j for j, i in enumerate(bits(t)) if (a >> i) & 1)
    gap = short.bit_length() - m//2
    assert gap >= 0
    if gap:
        assert gap <= 2 and gap < B.bit_length()
        assert short == mask(m//2, short >> (m//2))
    else:
        assert short == (1 << (m//2))-1
        assert h in (2, 4, 6, 8, 10) and (m//h) % 2
    return h, gap


def projected(k, w, a, b, template):
    fc = min(FRONT, len(template))
    front = Front(k, w, a, b, template[:fc], 4*w-1)
    state = ()
    for layer in reversed(template[fc:]):
        state = step(2*w, layer, state)
    return front, state


def family(w, s, a, b, stops):
    # k=5,...,21 need no repeated-layer assertion.
    for k in range(5, START):
        u, v = expand(a, w, k), expand(b, w, k)
        front, state = projected(k, w, u, v, pack(k, w, u, v))
        c = front.check(state)
        if c is not None:
            stops.append(c)
    periods = []
    for k in (START, START+1):
        u, v = expand(a, w, k), expand(b, w, k)
        assert (u | v).bit_length() == k*w+s+1
        template = pack(k, w, u, v)
        bulk = template[5]
        assert set(template[5:-5]) == {bulk}
        front, state = projected(k, w, u, v, template)
        seen = {}
        i = 0
        while state not in seen:
            seen[state] = i
            c = front.check(state)
            if c is not None:
                stops.append(c)
            state = step(2*w, bulk, state)
            i += 1
        periods.append([seen[state], i-seen[state]])
    return periods


def check(y, trace=False):
    assert 1 <= y <= 5
    stats, hits = Counter(), {}
    records, stops = [], []
    for B in range(1 << (y-1), 1 << y):
        w = period(B)
        if trace:
            print("shape", y, B, w, flush=True)
        # All short k, plus the complete range allowed after halving.
        for m in range(y+1, max(5*w-y+1, 53)):
            stats["finite_lengths"] += 1
            for a, b in partitions(m, B):
                stats["finite_colours"] += 1
                if m > 52 and regular(m, w, a, b, B):
                    stats["finite_regular"] += 1
                    continue
                for pair in finite(m, B, a, b):
                    assert m <= 52
                    solutions = hits.setdefault((m, B), set())
                    assert pair not in solutions
                    solutions.add(pair)
        if y == 1:  # Larger lengths are covered by the gap-one theorem.
            continue
        for s in range(w):
            m = 5*w+s+1-y
            for a, b in partitions(m, B):
                stats["families"] += 1
                # Every represented m is divisible by 3 in this case.
                if w % 3 == m % 3 == 0:
                    stats["prime"] += 1
                    records.append([B, s, "prime"])
                    continue
                reg = regular(m, w, a, b, B)
                if reg:
                    stats["regular"] += 1
                    records.append([B, s, "regular", *reg])
                    continue
                assert m > 52
                stats["transfer"] += 1
                if trace:
                    print("transfer", y, B, w, s, hex(a), flush=True)
                r = family(w, s, a, b, stops)
                records.append([B, s, "transfer", *r])
    found = [[2*m, B, len(v), *min(v)] for (m, B), v in sorted(hits.items())]
    return dict(gap=y, counts=dict(stats), survivors=found,
                last=max(stops, default=-1), exact=len(stops), checks=records)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("gaps", type=int, nargs="*")
    cli.add_argument("--trace", action="store_true")
    args = cli.parse_args()
    for y in args.gaps or range(1, 6):
        print(json.dumps(check(y, args.trace), sort_keys=True), flush=True)
