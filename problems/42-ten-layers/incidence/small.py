"""Small lower bounds by deterministic enumeration, with a second test at every leaf."""
from collections import Counter
from itertools import combinations, permutations
from three_layers import exchange, image, summarize, local, correct


def matchings(sites):
    if not sites:
        yield ()
        return
    i = sites[0]
    yield from matchings(sites[1:])
    for k in range(1, len(sites)):
        for tail in matchings(sites[1:k] + sites[k+1:]):
            yield ((i, sites[k]),) + tail


def representatives(n):
    """Odd width. Erase repeats, then filter by the two extension rules."""
    m = n//2
    assert n == 2*m+1
    first = tuple((2*i, 2*i+1) for i in range(m))
    reps = set()
    ordered = []
    count = 0
    for row in matchings(tuple(range(n))):
        if set(first).intersection(row):
            continue
        free = set(range(n))
        for a, b in row:
            free.difference_update((a, b))
        if len(free) > 1:
            if n-1 in free:
                continue
            if any(i%2 != j%2 and i//2 != j//2 for i, j in combinations(free, 2)):
                continue
        count += 1
        if row in reps:
            continue
        ordered.append((first, row))
        for perm in permutations(range(m)):
            label = [2*perm[i//2] + i%2 for i in range(n-1)] + [n-1]
            edges = tuple(sorted(tuple(sorted((label[a], label[b]))) for a, b in row))
            reps.add(edges)
    assert len(reps) == count
    return ordered, count


def follow(columns, row):
    out = list(columns)
    for i, j in row:
        out[i] = columns[i] | columns[j]
        out[j] = columns[i] & columns[j]
    return out


def adjacent(n):
    return [f for f in range(1 << (n-1)) if not (f & (f >> 1))]


def test_leaf(n, words, summary, partner, f, counts):
    """The rank test and a direct complement test must agree."""
    a = [(i, partner[i]) for i in range(n) if i < partner[i]]
    new = [exchange(x, a) for x in words]
    # The second calculation uses literal words at every uncovered boundary.
    accepted = True
    plain = True
    for k in range(1, n):
        if f & (1 << (k-1)):
            continue
        if local(summary, k, partner) is None:
            accepted = False
        tests = [u for u in new if u.bit_count() == k]
        failures = set()
        for u in tests:
            failures.update(i for i in range(n) if (u ^ correct(u)) >> i & 1)
        l = sorted(i for i in failures if i < k)
        r = sorted(i for i in failures if i >= k)
        if len(l) != len(r) or not any(
            all(exchange(u, tuple(zip(l, order))) == correct(u) for u in tests)
            for order in permutations(r)
        ):
            plain = False
    assert accepted == plain
    assert not accepted, (n, words, partner, f)
    counts['leaves'] += 1


def endings(n, words, rows, counts):
    """A column is one integer, in increasing order of zero count."""
    seq = sorted(words, key=lambda x: (x.bit_count(), x))
    base = [sum(((x >> i) & 1) << k for k, x in enumerate(seq)) for i in range(n)]
    zcount = [x.bit_count() for x in seq]
    full = (1 << len(seq))-1
    finals = adjacent(n)
    all_f = (1 << len(finals))-1
    allow = {}
    for l in range(1, n+1):
        for h in range(l, n+1):
            varies = (1 << (h-1)) - (1 << (l-1))
            allow[l, h] = sum(1 << v for v, f in enumerate(finals)
                              if (varies & ~f).bit_count() <= 1)

    def covers(x):
        return allow[zcount[(x & -x).bit_length()-1], zcount[(full ^ x).bit_length()-1]+1]

    for third in rows:
        counts['fronts'] += 1
        data = follow(base, third)
        choices = [[] for _ in range(n)]
        combined = [0] * n
        for i in range(n):
            for j in range(i, min(i+8, n)):
                ok = covers(data[i] | data[j]) & covers(data[i] & data[j])
                if ok:
                    pair = (1 << i) | (1 << j)
                    choices[i].append((j, pair, ok))
                    combined[i] |= ok
                    if i != j:
                        choices[j].append((i, pair, ok))
                        combined[j] |= ok
        remain = all_f
        for v in combined:
            remain &= v
        if not remain:
            continue
        counts['survive'] += 1
        partner = list(range(n))
        sample = certificate = None

        def search(todo, possible):
            nonlocal sample, certificate
            counts['nodes'] += 1
            if not todo:
                if sample is None:
                    sample = {exchange(w, third) for w in words}
                    certificate = summarize(n, sample)
                while possible:
                    low = possible & -possible
                    test_leaf(n, sample, certificate, partner, finals[low.bit_length()-1], counts)
                    possible ^= low
                return
            i = (todo & -todo).bit_length()-1
            for j, pair, allowed in choices[i]:
                if possible & allowed and not (pair & ~todo):
                    partner[i] = j
                    partner[j] = i
                    search(todo ^ pair, possible & allowed)
                    partner[i] = i
                    partner[j] = j

        search((1 << n)-1, remain)


def whole(n):
    assert n in (7, 9)
    fronts, raw = representatives(n)
    rows = [()] if n == 7 else list(matchings(tuple(range(n))))
    counts = Counter()
    for a, b in fronts:
        endings(n, image(n, [a, b]), rows, counts)
    return (n, raw, len(fronts), len(rows), counts['fronts'], counts['survive'],
            counts['nodes'], counts['leaves'])


if __name__ == "__main__":
    for size in (7, 9):
        print(whole(size), flush=True)
