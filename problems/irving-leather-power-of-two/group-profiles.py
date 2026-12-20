#!/usr/bin/env python3
"""Audit the group estimates directly on lists, using Python 3.10+."""
from functools import cache
from hashlib import sha256
from itertools import permutations
from math import prod

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def rank_order(profile):
    """Construct the order of minimum stable assignments for rank thresholds."""
    men, women = profile
    n = len(men)
    agents = range(n)
    assert len(women) == n and 0 < n <= 256
    for row in men + women:
        assert sorted(row) == list(agents)
    mr = [[r.index(j) for j in agents] for r in men]
    wr = [[r.index(i) for i in agents] for r in women]

    def stable(mu):
        if sorted(mu) != list(agents):
            return False
        spouse = [0]*n
        for i, j in enumerate(mu):
            spouse[j] = i
        return all(wr[h][spouse[h]] < wr[h][i]
                   for i, j in enumerate(mu) for h in men[i][:mr[i][j]])

    def deferred(i, t):
        # Require man i to have rank >= t (worst is n-1). Each skipped
        # woman has to receive someone strictly better than i.
        start = [0]*n
        start[i] = t
        cut = [n]*n
        for j in men[i][:t]:
            cut[j] = wr[j][i]
        owner = [-1]*n
        free = list(agents)
        while free:
            a = free.pop()
            while True:
                if start[a] == n:
                    return None
                j = men[a][start[a]]
                start[a] += 1
                if wr[j][a] < cut[j]:
                    if owner[j] != -1:
                        free.append(owner[j])
                    owner[j] = a
                    cut[j] = wr[j][a]
                    break
        mu = bytes(men[a][start[a]-1] for a in agents)
        assert stable(mu) and mr[i][mu[i]] >= t
        return mu

    first = deferred(0, 0)
    base = bytes(mr[i][j] for i, j in enumerate(first))
    names = {}
    # Each new threshold from a through b has the same least assignment
    # if the first constrained optimum has rank b.
    reached = []
    for i in agents:
        row = [0]*(base[i]+1)
        while len(row) < n:
            mu = deferred(i, len(row))
            if mu is None:
                break
            k = names.setdefault(mu, len(names))
            r = mr[i][mu[i]]
            mask = row[-1] | (1 << k)
            row.extend([mask]*(r+1-len(row)))
        reached.append(row)
    pairs = set(enumerate(first))
    points = []
    lower, upper = [], [0]*len(names)
    for mu, k in names.items():
        ranks = bytes(mr[i][j] for i, j in enumerate(mu))
        pairs.update(enumerate(mu))
        points.append(ranks)
        pred = 0
        for i, r in enumerate(ranks):
            pred |= reached[i][r]
        assert (pred >> k) & 1
        lower.append(pred)
        for v in bits(pred):
            upper[v] |= 1 << k
    assert all(lower[i] & upper[i] == 1 << i for i in range(len(points)))
    return points, lower, upper, base, pairs, stable


def count(profile, compare=False):
    """Count ideals by deletion. No decomposition of the profile is used."""
    men, women = profile
    points, down, up, base, pairs, stable = rank_order(profile)
    n, m = len(men), len(points)
    comparable = [a | b for a, b in zip(down, up)]

    def pivot(mask):
        return max(bits(mask), key=lambda i:
                   (down[i] & mask).bit_count() * (up[i] & mask).bit_count())

    @cache
    def solve(mask):
        if mask == 0:
            return 1
        # Find the comparability component meeting the least significant bit.
        part = front = mask & -mask
        while front and part != mask:
            new = 0
            for i in bits(front):
                new |= comparable[i]
                if (new | part) & mask == mask:
                    break
            front = new & mask & ~part
            part |= front
        if part != mask:
            return solve(part)*solve(mask ^ part)
        k = pivot(mask)
        return solve(mask & ~up[k]) + solve(mask & ~down[k])

    full = (1 << m)-1
    total = solve(full)
    calls = solve.cache_info().currsize
    solve.cache_clear()
    if compare:
        seen = set()

        def emit(mask, ranks):
            if not mask:
                mu = bytes(row[r] for row, r in zip(men, ranks))
                assert mu not in seen and stable(mu)
                seen.add(mu)
            else:
                k = (mask & -mask).bit_length()-1
                emit(mask & ~up[k], ranks)
                emit(mask & ~down[k], bytes(map(max, ranks, points[k])))

        emit(full, base)
        assert len(seen) == total
        assert {p for mu in seen for p in enumerate(mu)} == pairs
        digest = sha256(b"".join(sorted(seen))).hexdigest()
        if n <= 8:
            for mu in permutations(range(n)):
                if stable(mu):
                    seen.remove(bytes(mu))
        else:
            blocking_search(men, women, seen.remove)
        assert not seen
        print("  assignment digest", digest)
    return total, pairs, m, calls


def blocking_search(men, women, visit):
    """Branch on one man's partner. Eliminate reuse and decided blocking pairs."""
    n = len(men)
    assert n <= 16
    agents = range(n)
    compat = [[[sum(1 << b for b in agents if a != b
                    and not (men[i].index(b) < men[i].index(a)
                             and women[b].index(i) < women[b].index(j))
                    and not (men[j].index(a) < men[j].index(b)
                             and women[a].index(j) < women[a].index(i)))
                for j in agents] for a in agents] for i in agents]
    choice = [0]*n

    def rec(left, avail):
        if not left:
            visit(bytes(choice))
            return
        i = min(left, key=lambda j: avail[j].bit_count())
        rest = [j for j in left if j != i]
        for a in bits(avail[i]):
            choice[i] = a
            line = compat[i][a]
            new = avail.copy()
            for j in rest:
                new[j] &= line[j]
                if not new[j]:
                    break
            else:
                rec(rest, new)

    rec(list(agents), [(1 << n)-1]*n)


def witness(n, change):
    men = [[i ^ t for t in range(n)] for i in range(n)]
    if change in (4, 8):
        for i in range(change):
            r = men[i]
            r[1], r[2] = r[2], r[1]
    women = [[] for _ in range(n)]
    for c in reversed(list(zip(*men))):
        assert sorted(c) == list(range(n))
        for i, j in enumerate(c):
            women[j].append(i)
    if change == -1:
        for r in women[:2]:
            r[0], r[1] = r[1], r[0]
    return men, women


def benchmark(n):
    a, b, d = 10, 268, 20
    size = 8
    while size < n:
        a, b, d = b, 3*b*b-2*a**4, b*d
        size *= 2
    assert size == n
    return b, d


def examples(n, compare):
    opt, loss = benchmark(n)
    for change, k in [(0, 0), (4, 7), (8, 9), (-1, 10)]:
        total, pairs, m, calls = count(witness(n, change), compare)
        assert total == opt-k*loss//10
        absent = {(i, j) for i in range(n) for j in range(n)} - pairs
        assert absent == ({(n-2, 1), (n-1, 0)} if change == -1 else set())
        print("n", n, "change", change, "stable", total,
              "pairs", len(pairs), "generators", m, "subproblems", calls)


class Stream:
    """Use a fixed reproducible permutation stream for the noncanonical tests."""

    def __init__(self, seed):
        self.state = seed

    def choice(self, n):
        self.state = (self.state * 48271) % 2147483647
        return self.state % n

    def perm(self, seq):
        a = list(seq)
        for k in range(len(a)-1, 0, -1):
            j = self.choice(k+1)
            a[j], a[k] = a[k], a[j]
        return a


def grouped(m, seed, mode):
    """Construct an outer binary schedule and arbitrary local lists."""
    rng = Stream(seed)

    def image(a, d):
        if d == 1:
            return [a]
        u = image(a, d//2)
        v = image(a + d//2, d//2)
        return u+v if rng.choice(2) else v+u

    pos = [rng.perm(range(m))]
    for t in range(1, m):
        d = t & -t
        row = pos[-1].copy()
        for a in range(0, m, 2*d):
            for i, j in enumerate(image(a+d, d), a):
                row[i], row[j] = row[j], row[i]
        pos.append(row)
    assert all(len(set(col)) == m for col in zip(*pos))
    men, women = ([[] for _ in range(8*m)] for _ in range(2))
    labels = range(8)
    for t in range(m):
        for i, j in enumerate(pos[t]):
            if mode == "shuffled" or (mode == "mixed" and (i+t) % 3 == 1):
                p = [rng.perm(labels) for _ in labels]
                q = [rng.perm(labels) for _ in labels]
            else:
                delta = 0 if mode in ("regular", "isomorphic") else (0, 4, 8)[(i+t) % 3]
                p, q = witness(8, delta)
            left = list(labels) if mode == "regular" else rng.perm(labels)
            right = list(labels) if mode == "regular" else rng.perm(labels)
            for u in labels:
                men[8*i+left[u]].extend(8*j+right[v] for v in p[u])
                women[8*j+right[u]][:0] = [8*i+left[v] for v in q[u]]
    return (men, women), pos


def restrict(profile, left, right):
    def project(side, who, other):
        index = {x: i for i, x in enumerate(other)}
        return [[index[y] for y in side[i] if y in index] for i in who]
    return project(profile[0], left, right), project(profile[1], right, left)


def inspect(profile, pos, compare=False):
    """Compare counts of the profile and its induced components as separate inputs."""
    m = len(pos)
    cells = {}
    local = set()
    for i in range(m):
        for t in range(m):
            j = pos[t][i]
            people = range(8*i, 8*i+8)
            partners = range(8*j, 8*j+8)
            z, pairs, _, _ = count(restrict(profile, people, partners))
            local.update((8*i+a, 8*j+b) for a, b in pairs)
            bad = len(pairs) < 64
            assert z <= 268 and (z <= 254 or z == 268) and (not bad or z <= 248)
            cells[i, t] = z, bad

    def groups(left, lo, width):
        # Components of positions lo through lo+width-1, ignoring all orders
        # within cells. The test reconstructs them from the group incidences.
        blocks = {}
        for i in left:
            key = tuple(sorted(pos[t][i] for t in range(lo, lo+width)))
            blocks.setdefault(key, []).append(i)
        assert sorted(j for k in blocks for j in k) == sorted(pos[lo][i] for i in left)
        assert all(len(v) == width for v in blocks.values())
        return tuple(tuple(v) for v in blocks.values())

    def beta(a, b):
        # Return 40*A*beta, using the unnormalized counts of the two cells.
        if not (a[1] or b[1]):
            return 20*(2*268**2-a[0]**2-b[0]**2)
        return sum(40*10320 if bad else 3*(268**2-z**2) for z, bad in (a, b))

    rootpairs = set()

    def numbers(left, lo, width):
        return [node(component, lo) for component in groups(left, lo, width)]

    @cache
    def node(left, lo):
        r = len(left)
        if r == 1:
            return cells[left[0], lo][0]
        right = sorted(pos[lo][i] for i in left)
        men = [i*8+u for i in left for u in range(8)]
        women = [j*8+u for j in right for u in range(8)]
        part = restrict(profile, men, women)
        z, pairs, _, _ = count(part, compare and r == m)
        if r == m:
            rootpairs.update(pairs)
        opt, loss = benchmark(8*r)
        assert z <= opt
        marked = any(cells[i, t][1] for i in left for t in range(lo, lo+r))
        if marked:
            assert z <= opt-loss
        if z > opt-loss:
            assert 10*(opt-z) in (0, 7*loss, 9*loss)
        if r == 2:
            x, u = (cells[i, lo] for i in left)
            y, v = (cells[i, lo+1] for i in left)
            price = beta(x, y)+beta(u, v)+40*((x[0]-u[0])**2+(y[0]-v[0])**2)
            assert price <= 80*(opt-z)
        else:
            q = r//4
            intervals = [prod(numbers(left, lo+j*q, 2*q)) for j in range(3)]
            overlaps = [prod(numbers(left, lo+j*q, q)) for j in (1, 2)]
            assert z == sum(intervals)-sum(overlaps)
            outside = 2*benchmark(4*r)[0]**2 - intervals[0] - intervals[2]
            assert 5*(opt-z) >= 2*outside
            if r >= 8:
                assert opt-z >= outside
        return z

    z = node(tuple(range(m)), 0)
    assert local <= rootpairs
    print("  nodes", node.cache_info().currsize, "stable", z, "local pairs",
          len(local), "global", len(rootpairs), "additional", len(rootpairs-local))
    return z, len(rootpairs-local)


def run():
    for n in (8, 16, 32, 64):
        examples(n, n <= 16)
    additional = 0
    for m in (2, 4, 8):
        for mode in ("regular", "isomorphic", "varied", "mixed", "shuffled"):
            seed = 903*m+1
            print("groups", m, "seed", seed, "mode", mode)
            z, extra = inspect(*grouped(m, seed, mode),
                               compare=m == 2 and mode in ("mixed", "shuffled"))
            if mode == "regular":
                assert z == benchmark(8*m)[0]
            additional += extra
    assert additional > 0
    print("all profile checks passed")


if __name__ == "__main__":
    run()
