"""Independent literal evaluator and tests for projections and coded cuts."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from json import dumps
from math import isqrt
from random import Random

from activation_projection import project, universal
from pointer_boards import Certificate, Layout
from trees import Node, bits, demand, predict
from sections import subsets


def compile_spec(board, c):
    """Create separate positive and negative requirements, without a decoder."""
    ones = zeros = 0
    low, high, scans = [], [], []
    L, q = board.L, board.q
    full = (1 << L)-1
    edge = [v.bit_length()-1 for v in bits(c.edge)]
    active = [v.bit_length()-1 for v in bits(c.boards)]
    for k, b in enumerate(active):
        cell = c.heads[b]
        col = cell % q
        u, v = [], []
        for r in range(q):
            off = (b*q*q + q*r + col)*board.length
            u.append(full << off)
            v.append(full << (off+L))
            if r*q+col == cell:
                ones |= full << (off+3*L)
                zeros |= full << (off+2*L)
            else:
                low.append(full << (off+2*L))
                high.append(full << (off+3*L))
        scans.append((u, v))
        fields = [(edge[0], board.m), (edge[1], board.m), (c.boards, board.B),
                  (c.heads[active[(k+1) % len(active)]], 2*board.d)]
        for j, row in enumerate(c.zeros[b]):
            fields.append((None if j == col else row, board.d))
            if j != col:
                off = (b*q*q + q*row + j)*board.length
                ones |= full << (off+L)
                zeros |= full << off
        addr = (b*q*q + cell)*board.length + 4*L
        for word, width in fields:
            for j in range(width):
                if word is not None:
                    value = (word >> j) & 1
                    ones |= 1 << (addr+value)
                    zeros |= 1 << (addr+1-value)
                addr += 2
    return c.edge, ones, zeros, low, high, scans


def satisfies(x, masks, q):
    for group in masks:
        cost = 0
        for p in group:
            if not p & x:
                return False
            cost += (p & x & -(p & x)).bit_length() - (p & -p).bit_length()+1
        if cost > 8*q:
            return False
    return True


def profile(x, board, specs):
    # 0 and 1 mean constants. An edge mask is a three-input profile.
    out = []
    for edge, ones, zeros, low, high, scans in specs:
        if ones & ~x or not all(x & p for p in low):
            continue
        if not satisfies(x, (a for a, _ in scans), board.q):
            continue
        visible = not zeros & x and all(~x & p for p in high)
        visible &= satisfies(~x, (b for _, b in scans), board.q)
        out.append(edge if visible else 1)
    demand(len(out) <= 1 or set(out) == {1}, 'conflicting witnesses')
    return out[0] if out else 0


def menu(edge, m):
    if edge <= 1:
        return [edge]*(2 << m)
    i = edge & -edge
    return [int(bool((t & (edge ^ i)) or ((t & i) and (t >> m))))
            for t in range(2 << m)]


def direct(m):
    q = 2
    layout = Layout(m, q)
    all_certs = tuple(layout.certificates())
    specs = [compile_spec(layout, c) for c in all_certs]
    rng = Random(20261227)
    out = Counter(certificates=len(specs), controls=layout.total)
    words = set()
    stride = max(1, len(all_certs)//16)
    for c in all_certs[::stride]:
        rows = [list(cols) for cols in c.zeros]
        for v in bits(c.boards):
            b = v.bit_length()-1
            cell = c.heads[b]
            rows[b][cell % q] = cell//q
        negative = layout.negative(rows)
        active = layout.install(negative, c)
        demand(profile(negative, layout, specs) == 0, 'negative')
        demand(profile(active, layout, specs) == c.edge, 'positive')
        words.update((negative, active))
        if m == 2:
            words.update(active ^ (1 << i) for i in range(layout.total))
        else:
            for _ in range(8):
                words.add(active ^ (1 << rng.randrange(layout.total)))
    words.update(rng.getrandbits(layout.total) for _ in range(80))
    for x in sorted(words):
        z = profile(x, layout, specs)
        v = menu(z, m)
        out['inputs'] += 1
        out['activated'] += int(z > 1)
        for y in range(1 << m):
            demand(layout.pivotal(x, y) == v[(1 << m) | y] - v[y], 'signed answer')
            out['pivots'] += 1
        i = 1 << rng.randrange(layout.total)
        other = menu(profile(x ^ i, layout, specs), m)
        low, high = (other, v) if x & i else (v, other)
        demand(all(a <= b for a, b in zip(low, high)), 'raw monotonicity')
        out['ordered'] += len(low)
    # An invalid field outside the prescription is harmless.
    c = all_certs[0]
    assignment = layout.install(layout.negative(c.zeros), c)
    header = c.heads[0]
    unused = layout.start(0, header)+4*layout.L+2*(layout.fixed+(header % q)*layout.d)
    if c.boards & 1:
        demand(profile(assignment | (3 << unused), layout, specs) == c.edge, 'unused rail')
        tag = layout.start(0, header)+4*layout.L
        demand(profile(assignment | (3 << tag), layout, specs) == 1, 'required rail')
    return out


def cover_test():
    out = Counter()
    for n in range(9):
        for r in range(1, 4):
            words = universal((1 << n)-1, r)
            for j in range(min(r, n)+1):
                for pos in combinations(range(n), j):
                    mask = sum(1 << i for i in pos)
                    demand({x & mask for x in words} == set(subsets(mask)), 'universal list')
                    out['patterns'] += 1 << j
            out['lists'] += 1
            out['longest'] = max(out['longest'], len(words))
    return out


def source(t, free, y):
    if all(t[v | y] == t[y] for v in subsets(free)):
        return t[y]
    # Switch order on alternate branches and prune irrelevant variables.
    order = list(bits(free))
    if y.bit_count() & 1:
        order.reverse()
    i = next(i for i in order if any(t[y | v] != t[y | v | i]
                                     for v in subsets(free ^ i)))
    return Node(i, source(t, free ^ i, y), source(t, free ^ i, y | i))


def projections(first, stop):
    """All possible four-bit source functions, two control bits."""
    out = Counter()
    for word in range(first, stop):
        t = tuple(word >> i & 1 for i in range(16))
        info = {}
        h = project(source(t, 15, 0), 5, 2, info)
        for x in subsets(10):
            demand(predict(h, x) == max(t[x | w] for w in subsets(5)), 'projection')
        out.update(tables=1, truths=4, leaves=info['leaves'])
        out['runs'] = max(out['runs'], info['max_runs'])
    return out


def adaptive():
    """Changing witnesses in an address section, with more than two names."""
    out = Counter()
    for m in range(3, 7):
        edges = [(1 << i, 1 << j) for i in range(m) for j in range(m) if i != j]
        n = (1+len(edges)).bit_length()
        hidden = (1 << m)-1
        xbits = ((1 << n)-1) << m

        def value(x):
            z = x >> m
            if z >= len(edges):
                return 0
            a, b = edges[z]
            return int(bool(x & a and not x & b))

        t = [value(x) for x in range(1 << (n+m))]
        info = {}
        h = project(source(t, hidden | xbits, 0), hidden, 2, info)
        for address in subsets(xbits):
            demand(predict(h, address) == (address >> m < len(edges)), 'adaptive')
            out['addresses'] += 1
        out['max_runs'] = max(out['max_runs'], info['max_runs'])
        out['max_seen'] = max(out['max_seen'], info['max_seen'])
        out['explicit'] += info['leaves']
    return out


def geometry():
    """Large theorem parameters and a short affine cut code for m=16.

    Only incidences and integer inequalities are checked at this size.
    """
    out = []
    for h in (4, 16, 36, 64):
        m = 1 << h
        k = 1 << (8*m*h-1).bit_length()
        B = 4*k*k
        q = B*B
        a = q.bit_length()-1
        W = k*q*q
        b = isqrt(h)
        M = b*W//m+1
        N = B*q*q*(12*a+2*(2*m+B+2*a+q*a))
        R = W*h//256
        U = M-ceil_cuberoot(27*M*M)
        demand(8*m*h <= k and M & 1 and b*W == m*(M-1), 'sizes')
        demand(16*(q*q)+B*(16*q+6*a*q+2*(2*m+B+2*a+q*a)+6*a*q) <= 40*q*q,
               'lookup cost')
        demand(8*R*16 < k*h*q*q and 4*(k//2-(h-1)*m) >= k, 'cut budget')
        if h == 4:
            p = 521
            demand(all(p % v for v in range(2, isqrt(p)+1)), 'prime')
            count = (1 << (m-1))-1
            demand(k < p <= 4*k and count <= p**2, 'affine capacity')
            code = [divmod(z, p) for z in range(count)]
            demand(len(set(code)) == count, 'code collisions')
            # For distinct slopes there is one root in the entire field.
            for v in range(1, p):
                demand(len({v*i % p for i in range(p)}) == p, 'permutation')
        out.append(dict(h=h, k=k, q=q, W=W, M=M, N=N, R=R, floor_exam=U))
    return out


def ceil_cuberoot(x):
    lo, hi = 0, 1 << ((x.bit_length()+2)//3)
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**3 >= x:
            hi = mid
        else:
            lo = mid
    return hi


def deferred():
    """A prefix-responsive ordering. Update the live columns after each touch."""
    rng = Random(71225)
    m, q = 4, 4
    A = Layout(m, q)
    out = Counter()
    for length in range(2*q*q):
        for sample in range(10):
            forced = sample == 0
            cols = tuple(tuple(rng.randrange(q) for _ in range(q)) for _ in range(A.B))
            root = A.negative(cols)
            touched = [set() for _ in range(A.B)]
            b = 0
            for _ in range(length):
                free = sorted(set(range(q*q))-touched[b])
                if not free:
                    break
                u = rng.choice(free)
                touched[b].add(u)
                b = (b+1+((root >> A.start(b, u)) & 1)) % A.B
            holes = [[r*q+j for j, r in enumerate(col) if r*q+j not in touched[b]]
                     for b, col in enumerate(cols)]
            # On every tenth case also read one whole board. This covers
            # the boundary at which a particular edge loses the guarantee.
            if forced:
                touched[0] = set(range(q*q))
                holes[0] = []
            unspoiled = sum(1 << b for b, cells in enumerate(holes) if cells)
            heads = tuple(rng.choice(cells) if cells else 0 for cells in holes)
            for e in A.edges:
                if not A.accepts(e, unspoiled):
                    out['lost'] += 1
                    continue
                word = A.install(root, Certificate(e, unspoiled, heads, cols))
                for b in range(A.B):
                    for u in touched[b]:
                        delta = (word ^ root) >> A.start(b, u)
                        demand(not delta & ((1 << A.length)-1), 'changed answer')
                demand(A.pivotal(word, e & -e) and not A.pivotal(word, e ^ (e & -e)),
                       'failed conversion')
                out['extensions'] += 1
                out['changed'] += (word ^ root).bit_count()
    demand(out['lost'] and out['extensions'], 'unexercised conversion')
    return out


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('mode', choices=('direct', 'geometry', 'deferred', 'project', 'words'))
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int, default=65536)
    a = p.parse_args()
    if a.mode == 'direct':
        data = [direct(2), direct(3)]
    elif a.mode == 'geometry':
        data = geometry()
    elif a.mode == 'deferred':
        data = deferred()
    elif a.mode == 'project':
        data = projections(a.start, a.stop)
    else:
        data = dict(words=cover_test(), addresses=adaptive())
    print(dumps(data, sort_keys=True))
