"""Check five-layer obstructions using whole truth tables as Python integers."""

from itertools import chain, product

from cases import require


def support(n, words):
    # Bits are ordered by nondecreasing numbers of zeroes.
    full = (1 << len(words)) - 1
    level = [n - x.bit_count() for x in words]
    masks = [sum(1 << p for p, b in enumerate(level) if b == k) for k in range(n + 1)]
    require(all(masks) and level == sorted(level), "missing or out of order levels")
    goal = [sum(masks[: i + 1]) for i in range(n)]
    source = [sum(1 << p for p, x in enumerate(words) if x >> i & 1) for i in range(n)]

    def span(x):
        # If the rank interval is [a,b], return a-1 and b-1.
        a = level[((full ^ x) & (x + 1)).bit_length() - 1]
        b = level[x.bit_length() - 1]
        return a - 1, b

    def tags(f, i):
        # All ways of leaving at most one varying level to the penultimate row.
        lo, hi = span(f)
        if hi - lo > 3:
            return []
        active = tuple(range(lo + 1, hi + 1))
        needed = sum(1 << k for k in active)
        out = []
        for omitted in (0,) + active:
            off = 1 << omitted if omitted else 0
            on = needed ^ off
            if on & (on >> 1):
                continue
            token = 0
            if omitted:
                token = (f ^ goal[i]) & masks[omitted]
                require(token != 0, "incorrect interval")
                if i >= omitted:
                    token = -token
            out.append((on, off, token))
        return out

    # The first two unknown layers A,B. Store B output columns by position.
    # Stamp each with an immutable set of undirected A and B edges, loops allowed.
    def alternatives(i, table):
        yield i, table[i]
        for j, v in enumerate(table):
            if i == j:
                continue
            if table[min(i, j)] & ~table[max(i, j)]:
                yield j, (table[i] & v if i < j else table[i] | v)

    aopts = [list(alternatives(i, source)) for i in range(n)]
    sites = [{} for _ in range(n)]
    number = 0

    def save(i, j, p, q, x, y):
        nonlocal number
        l, h = span(x)
        b, c = span(y)
        if h - l > 7 or c - b > 7:
            return
        number += 1
        state = {i: p, p: i, j: q, q: j}
        # Two disjoint B gates may use the same A edge. Check equality
        # of the A mates wherever the two partial maps overlap.
        used = sum(1 << z for z in state)
        config = (used, state, number)
        sites[i].setdefault((l, h), []).append((x, j, p, config))
        if i != j:
            sites[j].setdefault((b, c), []).append((y, i, q, config))

    for i in range(n):
        for p, x in aopts[i]:
            save(i, i, p, p, x, x)
        for j in range(i + 1, n):
            for (p, x), (q, y) in product(aopts[i], aopts[j]):
                if p == j or q == i or p == q or not x & ~y:
                    continue
                save(i, j, p, q, x & y, x | y)

    # A record represents one pair (or an idle) of C. Each of its sites
    # names an A edge and asks to see the required B choice at the other end.
    records = []

    def emit(i, j, left, right, u, v):
        for (on, off, x), (yes, no, y) in product(u, v):
            a, b = on | yes, off | no
            if a & (a >> 1) or a & b:
                continue
            if x and abs(x) == abs(y):
                continue
            records.append((i, j, left, right, a, b, x, y))

    null = [(0, 0, 0)]
    for i in range(n):
        for x, j, p, (_, _, num) in chain.from_iterable(sites[i].values()):
            u = (i, p, j, num)
            emit(i, i, u, u, tags(x, i), null)
        for j in range(i + 1, n):
            for (r, s), aa in sites[i].items():
                for (t, u), bb in sites[j].items():
                    # For an active C edge its lower output can attain
                    # the least of the two ranks, its upper the greatest.
                    if s <= t:
                        continue
                    lo, hi = min(r, t), max(s, u)
                    if hi - lo >= 8 or i - lo > 3 or hi - j > 3:
                        continue
                    low_test = masks[lo + 4] if lo + 4 <= hi else 0
                    high_test = masks[hi - 3] if lo + 4 <= hi else 0
                    for x, k, p, (mask, ma, tag) in aa:
                        if k == j:
                            continue
                        bad = x & low_test
                        need = high_test & ~x
                        for y, l, q, (other, mb, nt) in bb:
                            if l == i or k == l or bad & y or need & ~y or not x & ~y:
                                continue
                            if mask & other and any(
                                mb[a] != b for a, b in ma.items() if a in mb
                            ):
                                continue
                            left, right = tags(x & y, i), tags(x | y, j)
                            if left and right:
                                emit(i, j, (i, p, k, tag), (j, q, l, nt), left, right)

    sizes = []
    while True:
        sizes.append(len(records))
        yes = [(1 << n) - 2] * n
        no = yes[:]
        all_sites = set()
        a_request, b_request, sign = set(), set(), {0}
        for i, j, left, right, on, off, x, y in records:
            sign.update((x, y))
            for z, p, v, num in (left, right):
                all_sites.add(z)
                yes[z] &= on
                no[z] &= off
                a_request.add((p, z))
                b_request.add((v, num))
        if len(all_sites) != n:
            return [
                len(words),
                number,
                sizes,
                "wire",
                min(set(range(n)) - all_sites) + 1,
            ]
        on = off = 0
        for a, b in zip(yes, no):
            on |= a
            off |= b
        off |= (on >> 1) | (on << 1)
        if on & off:
            return [
                len(words),
                number,
                sizes,
                "boundary",
                ((on & off) & -(on & off)).bit_length() - 1,
            ]
        kept = []
        for record in records:
            _, _, left, right, a, b, x, y = record
            if a & off or b & on or -x not in sign or -y not in sign:
                continue
            for z, p, _, num in (left, right):
                if (z, p) not in a_request or (z, num) not in b_request:
                    break
            else:
                kept.append(record)
        records = kept
        if len(records) == sizes[-1]:
            return [len(words), number, sizes, "survived", 0]
