"""Independent enumeration of the first two matchings, numbered from zero."""

from collections import Counter
from itertools import permutations


def require(test, message):
    if not test:
        raise ValueError(message)


def matchings(points):
    if not points:
        yield ()
        return
    a, tail = points[0], points[1:]
    yield from matchings(tail)
    for p, b in enumerate(tail):
        for later in matchings(tail[:p] + tail[p + 1 :]):
            yield ((a, b),) + later


def first(n):
    return tuple((i, i + 1) for i in range(0, n - 1, 2))


def encode(row, n):
    mate = list(range(n))
    for i, j in row:
        require(i < j and mate[i] == i and mate[j] == j, "invalid edge")
        mate[i], mate[j] = j, i
    return "".join(chr(65 + i) for i in mate)


def decode(code):
    row = tuple((i, ord(c) - 65) for i, c in enumerate(code) if i < ord(c) - 65)
    require(encode(row, len(code)) == code, "invalid matching code")
    return row


def extend(n, row):
    available = set(range(n))
    kept = []
    for i, j in row:
        if (i ^ 1) != j:
            kept.append((i, j))
            available.difference_update([i, j])
    while True:
        edge = next(
            (
                (i, j)
                for i in sorted(available)
                for j in sorted(available)
                if i < j and (i ^ 1) != j and (j == 2 * (n // 2) or i % 2 != j % 2)
            ),
            None,
        )
        if edge is None:
            return encode(kept, n)
        available.difference_update(edge)
        kept.append(edge)


def catalogue(n):
    counts = Counter(extend(n, row) for row in matchings(tuple(range(n))))
    codes = set(counts)
    keys = []
    covered = set()
    for code in sorted(codes):
        if code in covered:
            continue
        row = decode(code)
        orbit = set()
        for perm in permutations(range(n // 2)):
            for flip in (0, 1):
                p = [2 * perm[i // 2] + ((i % 2) ^ flip) for i in range(n - n % 2)]
                if n % 2:
                    p.append(n - 1)
                image = ((min(p[i], p[j]), max(p[i], p[j])) for i, j in row)
                orbit.add(encode(image, n))
        require(orbit <= codes and not covered & orbit and min(orbit) == code, "orbit")
        covered.update(orbit)
        keys.append((code, len(orbit), sum(counts[x] for x in orbit)))
    require(
        covered == codes and sum(c for _, _, c in keys) == sum(counts.values()), "cover"
    )
    return keys


def image(n, rows):
    words = set(range(1 << n))
    for row in rows:
        for i, j in row:
            u, v = 1 << i, 1 << j
            words = {x ^ (u | v) if (x & u and not x & v) else x for x in words}
    return sorted(words, key=lambda x: (n - x.bit_count(), x))


def lines():
    for n in (7, 8, 9, 10):
        k = int(n > 8)
        yield n, (first(n),) * k, "-", 1, 1
    for n in (11, 12):
        for code, orbit, count in catalogue(n):
            yield n, (first(n), decode(code)), code, orbit, count
