"""Test the perfect-incidence slot proof and explicit prime blocks.
All integer calculations. Run with assertions enabled.
"""
from collections import Counter
from itertools import combinations, permutations
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parent
lib = run_path(str(root/'chain-transfer.py'))
steps, profile, orders = (lib[k] for k in ('steps', 'profile', 'orders'))


def legal_word_count(pos, slots, empty=-1):
    # Every ascending slot is required because all pivot pairs point
    # from right to left. Inclusion-exclusion on the other slots,
    # excluding slot empty altogether when it is prescribed to be empty.
    choices = [i for i in range(len(slots)) if i != empty]
    total = 0
    for k in range(len(choices)+1):
        for use in combinations(choices, k):
            ways = 1
            for j in range(len(pos)-1):
                options = 1+sum(slots[i][0] <= j < slots[i][1] for i in use)
                ways *= options**(pos[j+1]-pos[j])
            total += (-1)**(len(choices)-k)*ways
    assert total >= 0
    return total


def label_count(pos, slots):
    # Independent calculation. Assign one chain label at a time,
    # keeping only which slots have become nonempty.
    counts = Counter({0: 1})
    for v in range(pos[-1]):
        options = [i for i, (x, y) in enumerate(slots) if pos[x] <= v < pos[y]]
        out = counts.copy()
        for mask, num in counts.items():
            for i in options:
                out[mask | (1 << i)] += num
        counts = out
    return counts


def slot_test(pos):
    k, m = len(pos), pos[-1]
    assert pos[0] == 0 and m > 10*k
    t = F(m, 2)+F(1, 4)
    for i in range(int(t)+1):
        for j in range(int(t)+1, m+1):
            assert 5*sum(i <= z <= j for z in pos) <= j-i
    F0 = [(b, a) for a, b in combinations(range(k), 2) if pos[a] < t < pos[b]]
    gain, loss = Counter(), Counter()
    total = 0
    stats = Counter()
    for piv in orders(k):
        slots = [(x, y) for x, y in steps(piv) if x < y]
        dp = label_count(pos, slots)
        full = (1 << len(slots))-1
        Z = legal_word_count(pos, slots)
        assert Z == dp[full]
        total += Z
        stats['orders'] += 1
        down = [(b, a) for b, a in steps(piv) if (b, a) in F0]
        p = len(down)
        J = [i for i, (a, b) in enumerate(slots) if (b, a) in F0]
        assert p == len(J)
        if not p:
            continue
        stats['crossing'] += 1
        for e in down:
            loss[e] += Z
        spans = [pos[b]-pos[a] for a, b in slots]
        aug = {j: legal_word_count(pos, slots, j) for j in J}
        assert all(aug[j] == dp[full ^ (1 << j)] for j in J)
        for j in J:
            a, b = slots[j]
            gain[b, a] += aug[j]
            if spans[j] < 4*p:
                stats['short'] += 1
                moved = sum(aug[i] for i in J if i != j and spans[i] >= spans[j])
                assert 3*spans[j]*aug[j] <= 9*p*Z+5*moved
            else:
                stats['long'] += 1
                assert spans[j]*aug[j] <= 3*p*Z
        S = sum(spans[j]*aug[j] for j in J)
        L = sum(pos[b]-pos[a] for b, a in down)
        assert 2*S <= 9*p*p*Z and L >= 5*p*p
    assert stats['short'] and stats['long']
    print('perfect m', m, 'k', k, 't', t, 'pivot cuts', *pos)
    print('pivot pairs point to lower cuts, total', total)
    print(*[f'{key}={stats[key]}' for key in sorted(stats)])
    weighted = 0
    for b, a in F0:
        delta = gain[b, a]-1-loss[b, a]
        weighted += (pos[b]-pos[a])*delta
        print(b, a, 'lost', loss[b, a], 'gained', gain[b, a]-1,
              'reversed total', total+delta)
    assert weighted < 0
    print('weighted sum', weighted)


def prime(g):
    # The smallest module containing each pair must be the whole set.
    n = len(g)
    full = (1 << n)-1
    for i, j in combinations(range(n), 2):
        block = (1 << i) | (1 << j)
        pending = 1 << j
        while pending:
            z = (pending & -pending).bit_length()-1
            pending &= pending-1
            splitters = (g[i] ^ g[z]) & ~block
            block |= splitters
            pending |= splitters
        if block != full:
            return False
    return True


def properties(g):
    n = len(g)
    full = (1 << n)-1
    inn = [full ^ g[i] ^ (1 << i) for i in range(n)]
    for i in range(n):
        assert not g[i] >> i & 1
        assert all((g[i] >> j & 1) == (inn[j] >> i & 1) for j in range(n))
    assert all(g[i] & inn[j] for i in range(n) for j in range(n) if g[i] >> j & 1)
    assert prime(g)
    return min(row.bit_count() for row in list(g)+inn)


def prime_test(p, b):
    # Explicit choices of the small tournament, checked from its entries.
    J = list(range(1, p))
    sq = {i*i % p for i in J}
    q = p-1
    r = 2*q+2
    same = lambda i, j: (i in sq) == (j in sq)
    beats = lambda i, j: (j-i) % p in sq
    assert 8*properties([sum(1 << (j-1) for j in J if beats(i, j)) for i in J]) >= 3*q
    for i in J:
        local = [j for j in J if j != i and same(i, j)]
        assert len(local) == q//2-1
        x = sum(beats(i, j) for j in local)
        assert 8*min(x, len(local)-x) >= q

    # Chain and pivot indices inside each block start at one.
    labels = [(block, pivot, i) for block in range(b)
              for pivot, count in [(False, r), (True, q)] for i in range(1, count+1)]

    def edge(u, v):
        a, x, i = u
        c, y, j = v
        if a != c:
            return (a < c) != (x and y)
        if x and y:
            return beats(i, j)
        if not x and not y:
            return i < j
        if x:
            return (i in sq) == (j % 2 == 1)
        return not edge(v, u)

    g = [sum(1 << j for j, v in enumerate(labels) if edge(u, v)) for u in labels]
    d = properties(g)
    assert 8*d >= 3*q
    chain = tuple(i for i, (_, pivot, _) in enumerate(labels) if not pivot)
    X, pos, rho = profile(g, chain)
    W = sum(rho.values())
    assert len(X) == b*q and W == b*q*(r-2)//2
    used = set()
    for x in sorted(X):
        blk, _, i = labels[x]
        rank = sum(same(j, i) for j in range(1, i))
        a = 2*rank+(1 if i in sq else q+2)
        tri = (x, labels.index((blk, False, a)), labels.index((blk, False, a+1)))
        assert used.isdisjoint(tri) and all(g[s] >> t & 1 for s, t in steps(tri))
        used.update(tri)
    assert len(used) == 3*b*q
    print('prime family q', q, 'blocks', b, 'r', r, 'd', d,
          'm', len(chain), 'minimum deletion', len(X), 'W', W, 'all arcs have shortcuts')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    slot_test((0, 23, 28, 38, 43, 66))
    prime_test(11, 2)
    prime_test(19, 3)
