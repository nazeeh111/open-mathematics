#!/usr/bin/env python3
"""Independent finite checks of the cut criterion and the padded tables."""
from collections import deque
from itertools import chain, product
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ramp.check import table, windows
from selector import act, connected, reset, shortest, unary


def small():
    # Fix target 0. Enumerate both labelled rows, including identical rows.
    cases = words = covered = 0
    for n in (2, 3):
        for rows in product(product(range(n), repeat=n), repeat=2):
            if not connected(rows) or reset(rows, 0) is None:
                continue
            cases += 1
            d = len(shortest(rows, 0))
            limit = max(5, d)
            # A shortest path from 0 to a supplier has length at most n-1.
            returns = set()

            def extend(x, u):
                for i, f in enumerate(rows):
                    v = u + (i,)
                    if f[x] == 0:
                        returns.add(v)
                    elif len(v) < limit + n - 1:
                        extend(f[x], v)
            extend(0, ())
            suffixes = {v[i:] for v in returns for i in range(len(v)+1)}
            first = None
            for size in range(limit+1):
                for w in product(range(2), repeat=size):
                    words += 1
                    minimal = [i for i in range(size+1)
                               if not any(w[j:i] in returns for j in range(i))]
                    if size in minimal and w not in suffixes and first is None:
                        first = size
                    # Brute force every choice of cut indices.
                    forbidden = [(1 << i) | (1 << j) for i in range(size)
                                 for j in range(i+1, size+1)
                                 if act(rows, {0}, w[i:j]) == {0}]
                    full = (1 << (size+1)) - 1
                    width = max(mask.bit_count() for mask in range(full+1)
                                if all(mask & a != a for a in forbidden))
                    assert width == len(minimal)
                    # Directly enumerate all potential sets of suppliers.
                    paths = list(range(n))
                    visits = [1] + [0]*(n-1)
                    for i, a in enumerate(w, 1):
                        paths = [rows[a][x] for x in paths]
                        for x, y in enumerate(paths):
                            if y == 0:
                                visits[x] |= 1 << i
                    covers = [0]
                    for mask in visits:
                        covers += [s | mask for s in covers]
                    if covers[-1] == full:
                        covered += 1
                        assert width == min(i.bit_count() for i, s in enumerate(covers)
                                            if s == full)
            assert first == d
    return dict(tables=cases, words=words, fully_covered=covered)


def check_graph(rows):
    n = len(rows[0])
    assert len(rows) == 2 and all(len(f) == n for f in rows)
    rev = [[] for _ in range(n)]
    for f in rows:
        for x, y in enumerate(f):
            assert 0 <= y < n
            rev[y].append(x)
    for graph in (list(zip(*rows)), rev):
        seen = {0}
        todo = deque([0])
        while todo:
            for y in graph[todo.popleft()]:
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        assert len(seen) == n


def trie(rows, codes):
    n = len(rows[0])
    assert len(rows) == len(codes) == len(set(codes))
    assert all(t[:len(s)] != s for t in codes for s in codes if t != s)
    # Guard, starts, private failure states and prefixes of moving codes.
    states = [None] + [(x, ()) for x in range(n)] + [(x, None) for x in range(n)]
    send = {}
    for x in range(n):
        active = set()
        for f, c in zip(rows, codes):
            if f[x] != x:
                active.update(c[:i+1] for i in range(len(c)))
                send[x, c] = f[x]
        states.extend((x, s) for s in sorted(active))
    number = {s: i for i, s in enumerate(states)}
    a = [[0], [0], [1]]
    for x, s in states[1:]:
        for k in range(2):
            t = None if s is None else s + (k,)
            a[k].append(number.get((x, t), number[x, None]))
        y = send.get((x, s), x)
        a[2].append(1+y if y else 0)
    return a, states


def compressor(a, b, m, B, D, j):
    # Each pair of blocks rotates then removes at least the mean.
    W = [0]
    R = set(a)

    def block(k):
        W.extend([1]*k + [0])
        return act((a, b), R, [1]*k + [0])
    rounds = 0
    while R - {0, 1}:
        A = {x-1-D for x in R if x > 1}
        assert A <= set(range(m)) and A
        shift = max(range(m), key=lambda s: sum((x+s) % m < j-1 for x in A))
        R = block(shift)
        R = block(B+1)
        assert {0, 1} <= R and (len(R)-2)*m <= len(A)*(m-j+1)
        rounds += 1
    for k in (B, B+1, 0):
        R = block(k)
    assert R == {1}
    return W, rounds


def padded(j):
    (a, b), m, B, D = table(j, 1)
    M, F = len(a), B-2*m
    assert M == 64*j*j-14*j+1
    h = M // (M-1).bit_length()
    bits = (h-1).bit_length()
    ext = list(range(M, M+h))
    d = a + ext
    assert d[1+D+B] == 0
    d[1+D+B], d[M] = M, 0
    rows = [a+ext, b+ext, d]
    codes = [(0, 0), (0, 1), (1, 0)]
    for i in range(h-1):
        s = list(range(M+h))
        s[M+i], s[M+i+1] = M+i+1, M+i
        rows.append(s)
        codes.append((1, 1) + tuple(map(int, format(i, '0%db' % bits))))
    # Check all active guard positions and the surviving feed into 0.
    for u in range(D):
        if d[1+u]:
            assert u <= B and u+m >= B+j
            assert all(d[1+D+i] == 0 for i in range(B+1, B+j))
        if u <= F:
            assert d[1+u] == 0
    intervals = windows((a, b), 1, m, B, D, j)[1]
    inner, nodes = trie(rows, codes)
    binary, code, _, _, _ = unary(inner, 0)
    n = len(binary[0])
    assert len(nodes) <= 1+2*(M+h)+2*(3*M+1)+2*(2+bits)*(h-1)
    assert n == 1+4*len(nodes)
    check_graph(binary)

    def encode(w):
        seq = chain.from_iterable(codes[i]+(2, 2) for i in w)
        return tuple(chain.from_iterable(code(c) for c in seq))

    # Compute actual raw command maps on both guards and all nested starts.
    roots = list(range(M+h+2))
    transforms = []
    for i, f in enumerate(rows):
        g = roots[:]
        for c in encode([i]):
            g = [binary[c][x] for x in g]
        assert g == [0, 1] + [2+x for x in f]
        transforms.append(g)
    enter = (1,) + code(2)
    Q = set(range(n))
    start = act(binary, Q, enter)
    assert start <= set(roots)
    w = [0] + ([1]*(2*m)+[0])*j + [1]*(3*m-j) + [0]
    v = enter + encode(w) + code(2) + (1,)
    assert 0 not in act(binary, Q, v)
    assert len(v) <= 2+5*(2+4*len(w))
    r, rounds = compressor(a, b, m, B, D, j)
    rank = len(act(binary, start, encode(r)))
    assert rank <= h+3
    # Compose full resets using the raw command maps just checked.
    sweep = [2] + list(range(3, h+2))
    old_reset = (r + sweep)*h + r
    assert act(transforms, set(roots[2:]), old_reset) == {3}
    S = Q
    for _ in range(2):
        S = act(binary, S, (1,))
        for _ in range(2):
            S = act(binary, S, code(2))
            assert S <= set(roots)
            S = act(transforms, S, old_reset)
    assert S == {3}

    def height(x):
        y = (x-1) % len(nodes)
        return max(0, nodes[y][0]-M+1) if x and y else 0

    ht = list(map(height, range(n)))
    swaps = set(codes[3:])
    tests = list(product(range(2), repeat=10))
    rng = Random(6000+j)
    tests += [tuple(rng.randrange(2) for _ in range(3*F)) for _ in range(20)]
    tests += [encode(rng.randrange(h+2) for _ in range(12)) for _ in range(12)]
    tests += [encode(sweep*3), (0, 0, 1)+encode(sweep), enter+encode([2]*F)]
    exits = charged = 0
    for raw in tests:
        live = set(range(M+2, M+h+2))
        local = {0, 1, 2, 3}
        phase, pending, t = 0, (), 0
        for length, c in enumerate(raw, 1):
            if not c:
                phase = (phase+1) % 4
            else:
                if phase == 3:
                    t += pending in swaps
                    pending = ()
                elif phase:
                    pending += (phase-1,)
                phase = 0
            f = binary[c]
            if length <= F:
                local = {f[x] for x in local}
                assert 0 in local
            live = {f[x] for x in live if ht[f[x]]}
            H = {ht[x] for x in live}
            assert len(H) == len(live)
            assert sum(H)+h-len(H)+t >= h*(h+1)//2 and bits*t <= length
        exits = max(exits, h-len(live))
        charged = max(charged, t)
    assert exits >= 3 and charged >= 3*(h-1)
    return dict(j=j, base=M, path=h, states=n, lower=(j-1)*F, avoiding_length=len(v),
                intervals=intervals, rounds=rounds, prefix_length=len(enter)+len(encode(r)),
                prefix_rank=rank, raw_trials=len(tests), max_exits=exits, max_swaps=charged)


if __name__ == '__main__':
    assert __debug__
    print(json.dumps(dict(small=small(), padded=[padded(j) for j in (2, 3, 4)]),
                     indent=2, sort_keys=True))
