"""Exact controls for the family with a large increasing log quotient."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from runpy import run_path

common = run_path(str(Path(__file__).with_name("dense-cuts.py")))


def example(m):
    n = 2*m+2
    x, y = 2*m, 2*m+1
    rows = [0]*n

    def arc(i, j):
        assert i != j and not ((rows[i] >> j | rows[j] >> i) & 1)
        rows[i] |= 1 << j

    arc(x, y)
    for i in range(m):
        for step in range(1, m//2+1):
            arc(i, (i+step) % m)
        arc(i, y)
        arc(x, i) if i else arc(i, x)
        for k in range(m):
            arc(i, m+k)
        for k in range(i+1, m):
            arc(m+i, m+k)
        arc(y, m+i)
        arc(x, m+i) if (i+1) % 2 == 0 else arc(m+i, x)

    assert sum(t.bit_count() for t in rows) == n*(n-1)//2
    full = (1 << n)-1
    for i, j in combinations(range(n), 2):
        # Every module containing i,j must contain their entire closure.
        closed = (1 << i) | (1 << j)
        while closed != full:
            nxt = closed
            for k in range(n):
                if 0 < rows[k] & closed < closed:
                    nxt |= 1 << k
            assert nxt != closed
            closed = nxt
    for i in range(n):
        mark = 1 << i
        while mark != full:
            nxt = mark
            for j in range(n):
                if mark >> j & 1:
                    nxt |= rows[j]
            assert nxt != mark
            mark = nxt
    return tuple(rows), x, y


def cycles(g):
    n = len(g)
    total = 0
    for i in range(n-2):
        paths = {(1 << i, i): 1}
        for size in range(1, n-i+1):
            out = Counter()
            for (used, last), count in paths.items():
                if size >= 3 and g[last] >> i & 1:
                    total += count
                free = g[last] & ~used & ~((1 << i)-1)
                while free:
                    v = free & -free
                    out[used | v, v.bit_length()-1] += count
                    free -= v
            paths = out
    return total


def paths_from_zero(g, m):
    start = {(1, 0): 1}
    answer = 0
    while start:
        nxt = Counter()
        for (used, end), count in start.items():
            answer += count
            choices = g[end] & ~used & ((1 << m)-1)
            while choices:
                w = choices & -choices
                nxt[used | w, w.bit_length()-1] += count
                choices -= w
        start = nxt
    return answer


def check(m):
    g, x, y = example(m)
    t, err = common["scaling"](g, rounds=4000)
    a, b = t[x]/t[y], max(t[i]/t[j] for i, j in common["arcs"](g))
    assert a > 1 and (a-1)/a > 2*err and (b-a)/b > 4*err
    # Certify an integer bracket for the exact quotient and maximum.
    def bracket(u):
        k = int(u)
        assert (u-k)/u > 2*err and (k+1-u)/(k+1) > 2*err
        return k
    print("m", m, "prime and strong, floors of quotient and maximum",
          bracket(a), bracket(b))
    gains = (m-1)*paths_from_zero(g, m)
    losses = (4**((m+1)//2)-1)//3
    assert gains >= Fraction((m-1)*((1 << m)-1), m) > losses
    print("gains", gains, "losses", losses, "change", gains-losses)
    if m <= 7:
        h = list(g)
        h[x] ^= 1 << y
        h[y] ^= 1 << x
        pre, post = cycles(g), cycles(h)
        assert post-pre == gains-losses
        print("rows", *g)
        print("full totals before", pre, "after", post)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization")
    for order in (5, 7, 9, 11):
        check(order)
