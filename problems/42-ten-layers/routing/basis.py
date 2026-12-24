"""Small Boolean column operations and the complete list of two-layer openings."""
from functools import lru_cache
from itertools import permutations, product


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def bits(x):
    while x:
        yield (x & -x).bit_length()-1
        x &= x-1


def decode(code, width):
    require(len(code) % width == 0, "rows")
    rows = []
    for j in range(0, len(code), width):
        p = list(map(int, code[j:j+width]))
        require(all(a < width and p[a] == i for i, a in enumerate(p)), "matching")
        rows.append([(i, a) for i, a in enumerate(p) if i < a])
    return rows


@lru_cache(None)
def inputs(width):
    return tuple(sum(1 << x for x in range(1 << width) if x >> i & 1) for i in range(width))


def bad(v):
    invalid = 0
    for a, b in zip(v, v[1:]):
        invalid |= a & ~b
    return invalid


def step(columns, row):
    out = list(columns)
    for a, b in row:
        out[a], out[b] = out[a] & out[b], out[a] | out[b]
    return out


def matchings(free):
    if not free:
        yield ()
        return
    i, *rest = free
    yield from matchings(rest)
    for j in rest:
        for tail in matchings([x for x in rest if x != j]):
            yield ((i, j),)+tail


def encode(row):
    p = list(range(8))
    for i, j in row:
        p[i], p[j] = j, i
    return "".join(map(str, p))


def openings():
    seconds = list(matchings(range(8)))
    require(len(seconds) == len(set(seconds)) == 764, "matchings")
    choices = []
    for k in range(5):
        first = tuple((2*i, 2*i+1) for i in range(k))
        remaining = {row for row in seconds if set(first).isdisjoint(row)}
        for row in sorted(remaining):
            if row not in remaining:
                continue
            choices.append((encode(first)+encode(row), 0, 0))
            orbit = set()
            for a, b in product(permutations(range(k)), permutations(range(2*k, 8))):
                p = tuple(x for i in a for x in (2*i, 2*i+1))+b
                orbit.add(tuple(sorted((min(p[i], p[j]), max(p[i], p[j])) for i, j in row)))
            require(row in orbit and orbit <= remaining, "incorrect orbit")
            remaining.difference_update(orbit)
        require(not remaining, "incomplete orbit coverage")
    return choices
