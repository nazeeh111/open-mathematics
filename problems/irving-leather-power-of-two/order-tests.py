#!/usr/bin/env python3
"""Small exact tests for maximality, terminal substitutions and Latin trades."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations

SEED = [
    [(0, 1), (4, 5), (6, 7), (2, 3)],
    [(0, 2), (3, 1)],
    [(0, 4), (6, 2), (5, 3), (1, 7)],
    [(0, 2), (4, 6), (5, 7), (3, 1)],
    [(0, 1), (4, 7), (6, 5), (2, 3)],
    [(0, 2), (4, 6), (5, 7), (3, 1)],
    [(0, 4), (6, 2), (5, 3), (1, 7)],
    [(4, 5), (6, 7)],
]


def bits(n):
    while n:
        b = n & -n
        yield b.bit_length()-1
        n -= b


def binary(n):
    return [[(i, i ^ h) for i in range(n) if i < i ^ h]
            for j in range(1, n) for h in [j ^ (j-1)]]


def altered(n):
    prefix = binary(n)[:n-8]
    # All terminal groups begin together, so the cut no longer
    # straddles two 8-blocks. Hold the seed's first row until last.
    if n == 8:
        return SEED
    for j, layer in enumerate(binary(8)):
        other = [(u+b, v+b) for b in range(8, n, 8) for u, v in layer]
        prefix.append(SEED[0]+other if j == 0 else other)
    return prefix+SEED[1:]


def flatten(schedule):
    return [e for batch in schedule for e in batch]


def profiles(n, word):
    p = list(range(n))
    men = [[i] for i in range(n)]
    women = [[i] for i in range(n)]
    for a, b in word:
        p[a], p[b] = p[b], p[a]
        for i in (a, b):
            men[i].append(p[i])
            women[p[i]].append(i)
    for order in men+women:
        assert sorted(order) == list(range(n))
    return men, [v[::-1] for v in women]


def from_ideals(n, word):
    # Recurse by the next event. Skipping a swap forbids both its lines.
    p = list(range(n))
    found = set()

    def visit(t, frozen):
        if t == len(word):
            assert bytes(p) not in found
            found.add(bytes(p))
            return
        i, j = word[t]
        b = (1 << i) | (1 << j)
        visit(t+1, frozen | b)
        if b & frozen == 0:
            p[i], p[j] = p[j], p[i]
            visit(t+1, frozen)
            p[i], p[j] = p[j], p[i]

    visit(0, 0)
    return found


def from_rankings(n, men, women):
    # Pure assignment search. At a node (i,a), remove exactly choices
    # which reuse a or would produce a blocking pair with that match.
    M = [[row.index(x) for x in range(n)] for row in men]
    W = [[row.index(x) for x in range(n)] for row in women]
    full = (1 << n)-1
    p = [0]*n
    allowed = [[[sum(1 << b for b in range(n) if a != b
                     and not (M[i][b] < M[i][a] and W[b][i] < W[b][j])
                     and not (M[j][a] < M[j][b] and W[a][j] < W[a][i]))
                 for j in range(n)] for a in range(n)] for i in range(n)]
    left = [[sum(1 << (i*n+b) for b in range(n) if M[i][b] < M[i][a])
             for a in range(n)] for i in range(n)]
    right = [[sum(1 << (j*n+a) for j in range(n) if W[a][j] < W[a][i])
              for i in range(n)] for a in range(n)]

    def stable(mu):
        return not (sum(left[i][a] for i, a in enumerate(mu)) &
                    sum(right[a][i] for i, a in enumerate(mu)))

    found = set()

    def visit(live, avail):
        if not live:
            assert len(set(p)) == n and stable(p)
            assert bytes(p) not in found
            found.add(bytes(p))
            return
        i = min(bits(live), key=lambda x: avail[x].bit_count())
        live ^= 1 << i
        for a in bits(avail[i]):
            p[i] = a
            q = avail[:]
            for j in bits(live):
                q[j] &= allowed[i][a][j]
            visit(live, q)

    visit(full, [full]*n)
    if n <= 8:
        assert {bytes(mu) for mu in permutations(range(n)) if stable(mu)} == found
    return found


def order(n, word):
    pred, height, succ = [], [], [0]*len(word)
    last = [0]*n
    edges = set()
    for b, (x, y) in enumerate(word):
        p = last[x] | last[y]
        for i in bits(p):
            succ[i] |= 1 << b
        pred.append(p)
        height.append(1+max((height[i] for i in bits(p)), default=0))
        last[x] = last[y] = 1 << b
        last[x] |= p
        last[y] |= p
    for j, u in enumerate(pred):
        for i in bits(u):
            if not (succ[i] & u):
                edges.add((i, j))
    return pred, succ, edges, max(height, default=0)


def cuts(n, word, pred, succ):
    covers = []
    support = [(1 << a) | (1 << b) for a, b in word]
    by_person = [[j for j, e in enumerate(word) if a in e] for a in range(n)]

    def visit(free, chosen):
        if not free:
            covers.append(chosen)
            return
        a = next(bits(free))
        for j in by_person[a]:
            s = support[j]
            if s & free == s and not ((pred[j] | succ[j]) & chosen):
                visit(free ^ s, chosen | (1 << j))

    visit((1 << n)-1, 0)
    counts = Counter(c ^ (1 << i) for c in covers for i in bits(c))
    assert all(v == 1 for v in counts.values())
    return covers


def witness(n, target):
    word = flatten(altered(n))
    m, w = profiles(n, word)
    assert len(word) == n*(n-1)//2
    down, up, edges, height = order(n, word)
    candidates = cuts(n, word, down, up)
    for a, b in edges:
        assert any(c >> a & 1 and not (c >> b & 1) and
                   ((down[b] | up[b]) & c).bit_count() <= 2 for c in candidates)
    assert height == n
    found = from_rankings(n, m, w)
    assert len(found) == target
    assert from_ideals(n, word) == found
    print("strict", n, "height", height, "cuts", len(candidates), "covers", len(edges),
          "stable", len(found), sha256(b"".join(sorted(found))).hexdigest())
    if n == 8:
        print("men", *("".join(map(str, row)) for row in m))
        print("women", *("".join(map(str, row)) for row in w))


def supported(n, word):
    # Counts of filters supported in each allowed set.
    f = [1]*(1 << n)
    for i, j in word:
        q = (1 << i) | (1 << j)
        f = [f[s & ~q]+(f[s] if q & s == q else 0) for s in range(1 << n)]
    return f


def one_slot():
    a = supported(8, flatten(binary(8)))
    b = supported(8, flatten(binary(8))[::-1])
    u = supported(8, flatten(SEED)[::-1])
    assert a == b
    by_size = [0]*9
    for s in range(256):
        by_size[s.bit_count()] += a[s ^ 255]**2 * b[s] * u[s]
    print("terminal contributions", *by_size)
    assert sum(by_size) == 169760


def directions(n, values):
    return [values[i] ^ values[i-1] for i in range(1, n)]


def parallel(n, steps):
    return [(i, i ^ d) for d in steps for i in range(n) if i < i ^ d]


def butterfly():
    # Polynomials x^r + x + 1 at r=2,3,4 have primitive residue x.
    low_prev = low = 1
    for r in range(1, 5):
        n = 1 << r
        vertex = list(range(n))
        q = [1 << i for i in range(r)]
        if r == 1:
            low_prev, low = 1, 2
            continue
        low_prev, low = low, 2*low**2-low_prev**4
        b = parallel(n, q)
        vals = supported(n, b)
        assert vals[-1] == low
        labels = [0, 1]
        while len(labels) < n:
            u = labels[-1] << 1
            labels.append(u if u < n else u ^ (n+3))
        assert sorted(labels) == vertex
        moves = directions(n, labels)
        for j in range(n-r):
            span = {0}
            for d in moves[j:j+r]:
                span |= {x ^ d for x in span}
            assert len(span) == n
        # Use coordinates on the final r directions for proper supports.
        recode = [0]
        for d in moves[-r:]:
            recode.extend([x ^ d for x in recode])
        assert sorted(recode) == vertex
        aux = supported(n, parallel(n, moves))
        assert aux[-1] <= n*low
        for S in range((1 << n)-1):
            assert vals[S] == aux[sum(1 << recode[i] for i in bits(S))]
        print("independent directions", n, low, aux[-1])


def trades(n, r):
    # Vertices are (round, coset modulo span(1,delta)).
    d = (1 << (r+1))-1
    rows = list(range((1 << r)-1, n, 1 << (r+1)))
    group = (0, 1, d, d ^ 1)
    coset = {x: min(x ^ y for y in group) for x in range(n)}
    columns = sorted(set(coset.values()))
    vertices = [(a, x) for a in rows for x in columns]
    edges = []
    deg = Counter()
    pair = set()
    for a, b in combinations(rows, 2):
        s = a ^ b
        for x in columns:
            y = coset[x ^ s]
            if y <= x:
                continue
            E = [(a, x), (b, x), (a, y), (b, y)]
            edges.append(E)
            deg.update(E)
            for e in combinations(sorted(E), 2):
                assert e not in pair
                pair.add(e)
    assert all(deg[z] == len(rows)-1 for z in vertices)
    assert len(vertices) == n*len(rows)//4
    assert len(edges)*4 == len(vertices)*(len(rows)-1)
    return group, coset, edges


def check_trades(n):
    schedule = [[i ^ t for i in range(n)] for t in range(n)]
    base = [row[:] for row in schedule]
    used = set()
    chosen = []
    for r in range(1, n.bit_length()-2):
        group, coset, edges = trades(n, r)
        for E in edges:
            if used.intersection(E):
                continue
            chosen.append(E)
            used.update(E)
            shift = E[0][0] ^ E[1][0]
            for t, c in E:
                for z in group:
                    schedule[t][c ^ z] ^= shift
    assert schedule[0] == base[0]
    for row in schedule+list(zip(*schedule)):
        assert sorted(row) == list(range(n))
    for t in range(1, n):
        previous = {w: i for i, w in enumerate(schedule[t-1])}
        p = [previous[w] for w in schedule[t]]
        assert all(p[x] != x and p[p[x]] == x for x in range(n))
    decoded = set()
    for t in range(n):
        for i in range(n):
            change = schedule[t][i] ^ base[t][i]
            if not change:
                continue
            r = ((t+1) & -(t+1)).bit_length()-1
            d = (1 << (r+1))-1
            c = min(i ^ z ^ u for z in (0, 1, d, d ^ 1) for u in (0, change))
            decoded.add((min(t, t ^ change), change, c))
    assert decoded == {(E[0][0], E[0][0] ^ E[1][0], E[0][1]) for E in chosen}
    print("trades", n, len(chosen), len(decoded))


def trade_orders_16():
    # Replay every disjoint choice, including the empty one. Count ideals
    # by exact subsets in successive layers, independently of from_ideals.
    data = []
    for r in (1, 2):
        group, coset, edges = trades(16, r)
        for edge in edges:
            data.append((set(edge), group, edge[0][0] ^ edge[1][0]))
    table = [[i ^ t for i in range(16)] for t in range(16)]
    seen = set()
    counts = Counter()

    def flip(edge, group, s):
        for a, x in edge:
            for g in group:
                table[a][x ^ g] ^= s

    def enumerate_from(start, occupied):
        key = bytes(i for row in table for i in row)
        assert key not in seen
        seen.add(key)
        schedule = as_swaps(table)
        assert profiles(16, flatten(schedule))[0] == [list(x) for x in zip(*table)]
        counts[layer_total(schedule)] += 1
        for j in range(start, len(data)):
            edge, group, s = data[j]
            if edge.isdisjoint(occupied):
                flip(edge, group, s)
                enumerate_from(j+1, occupied | edge)
                flip(edge, group, s)

    enumerate_from(0, set())
    assert len(seen) == 184 and max(counts) == 195472
    print("all disjoint trades", len(seen), sorted(counts.items()))


def as_swaps(rows):
    n = len(rows)
    assert rows[0] == list(range(n))
    out = []
    for a, b in zip(rows, rows[1:]):
        p = [a.index(i) for i in b]
        assert all(i != j and p[j] == i for i, j in enumerate(p))
        out.append([(i, j) for i, j in enumerate(p) if i < j])
    return out


def layer_total(schedule):
    w = len(schedule[0])
    u = [1]*(1 << w)
    for a, b in zip(schedule, schedule[1:]):
        # zeta transform over supersets
        for i in range(w):
            for mask in range(1 << w):
                if not (mask >> i & 1):
                    u[mask] += u[mask | (1 << i)]
        pred = [sum(1 << i for i, f in enumerate(a) if set(e).intersection(f))
                for e in b]
        needed = [0]
        for m in pred:
            needed += [s | m for s in needed]
        u = [u[s] for s in needed]
    return sum(u)


def parallel_test(m):
    # Include a legal trade across two terminal groups of eight.
    # No prescribed eight-man subdivision in the traded companion.
    n = 2*m
    table = [[i ^ t for i in range(m)] for t in range(m)]
    for t in (1, 9):
        for i in range(8):
            table[t][i] ^= 8
            table[t][i+8] ^= 8
    other = [[(a+m, b+m) for a, b in row] for row in as_swaps(table)]
    tail = altered(m)
    schedule = binary(n)[:m]
    for j, row in enumerate(other):
        if j <= m-8:
            row = row+tail[j]
        schedule.append(row)
    schedule += tail[m-7:]
    profiles(n, flatten(schedule))
    last = list(range(n))
    height = [0]*n
    for j, row in enumerate(schedule):
        moved = {i for e in row for i in e}
        assert len(moved) == 2*len(row)
        assert all(last[i] != k for i, k in row)
        if j+1 < len(schedule):
            assert all(last[i] in moved for i in moved)
        for i, k in row:
            last[i], last[k] = k, i
            height[i] = height[k] = 1+max(height[i], height[k])
    assert max(height) == n
    print("parallel terminal groups", n, "height", max(height))


def original():
    from ast import literal_eval
    from pathlib import Path
    source = Path(__file__).with_name("saturated-control.txt").read_text()
    a, b = source.splitlines()[0][4:].split(" women ")
    men, women = literal_eval(a), literal_eval(b)
    m, w = profiles(8, flatten(SEED))
    fm, fw = [0, 6, 4, 5, 1, 3, 2, 7], [3, 2, 7, 1, 5, 0, 6, 4]
    assert all([fw[i] for i in m[j]] == men[fm[j]] for j in range(8))
    assert all([fm[i] for i in w[j]] == women[fw[j]] for j in range(8))
    print("seed to original", fm, fw)


def arithmetic():
    a = [1, 2]
    for k in range(2, 17):
        a.append(3*a[-1]**2-2*a[-2]**4)
    assert a[-1]*25**65536 > 57**65536
    # The estimates in the last section use only rational operations.
    b = [1, 2]
    for k in range(2, 7):
        b.append(2*b[-1]**2-b[-2]**4)
    rate, c, u, v = map(Fraction, ["2.575", "1.86", "4.8", "5.196"])
    assert u > c*rate and u > c*c
    assert 2*b[5] < c**32
    F = 1+rate
    for j in range(1, 7):
        l, z = b[j], b[j-1]
        F = F*F + l*l-z**4 + rate**(1 << j)*(l-z*z)
    assert F < v**64-u**64
    assert 2*v**64 > 3*u**64
    assert v < Fraction(57, 25)**2
    print("short counts", *b)
    print("scaled comparison at order 64", int(F*10**6 / v**64),
          int((v**64-u**64)*10**6 / v**64))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    original()
    trade_orders_16()
    for size in (16, 32):
        parallel_test(size)
    witness(8, 224)
    witness(16, 169760)
    one_slot()
    butterfly()
    for order_size in (8, 16, 32, 64, 128):
        check_trades(order_size)
    arithmetic()
