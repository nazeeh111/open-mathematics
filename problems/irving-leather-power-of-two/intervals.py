"""Independent small checks for intervals.md. Python 3.10+, standard library."""
from collections import Counter
from functools import cache
from itertools import permutations, zip_longest
from math import prod

if not __debug__:
    raise SystemExit("assertions required")


def times(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            c[i + j] += v * w
    return tuple(c)


@cache
def target(n):
    if n == 1:
        return (1,)
    if n == 2:
        return (1, 1)
    a, b = target(n // 2), target(n // 4)
    c = times(b, b)
    return tuple(3*u - 2*v for u, v in zip_longest(times(a, a), times(c, c), fillvalue=0))


def orbits(step):
    left = set(range(len(step)))
    masks = []
    while left:
        root = i = min(left)
        m = 0
        while i in left:
            m |= 1 << i
            left.remove(i)
            i = step[i]
        assert i == root and m.bit_count() > 1
        masks.append(m)
    return tuple(masks)


def antichains(n, layers):
    """Count by largest element, deleting all its strict ancestors."""
    past = [0] * n
    pred = []
    for layer in layers:
        for event in layer:
            actors = [j for j in range(n) if event >> j & 1]
            mask = 0
            for j in actors:
                mask |= past[j]
            for j in actors:
                past[j] = mask | (1 << len(pred))
            pred.append(mask)

    @cache
    def visit(mask):
        if not mask:
            return (1,) + (0,) * (n // 2)
        i = mask.bit_length() - 1
        rest = mask ^ (1 << i)
        a = visit(rest)
        b = visit(rest & ~pred[i])
        assert b[-1] == 0
        return (a[0],) + tuple(u+v for u, v in zip(a[1:], b))
    value = visit((1 << len(pred)) - 1)
    visit.cache_clear()
    return value


def layer_checks(n, layers):
    """Test all subintervals by direct forward reach and transitive closure."""
    count = 0
    for start in range(len(layers)):
        reach = [1 << i for i in range(n)]
        for end in range(start, len(layers)):
            reach = [sum(c for c in layers[end] if c & mask) for mask in reach]
            for mask in reach:
                assert mask.bit_count() >= end - start + 2
                assert mask.bit_count().bit_count() == 1
                for i in range(n):
                    if mask >> i & 1:
                        assert reach[i] == mask
            count += 1
    return count


def plus(i, j, m):
    # Z/m times (Z/2)^r in the encoding with the low coordinate mod m.
    return ((i//m) ^ (j//m))*m + (i+j) % m


def abelian(n, m):
    tables = [[plus(i, g, m) for i in range(n)] for g in range(n)]
    assert all(sorted(row) == list(range(n)) for row in tables)
    assert all(len(set(col)) == n for col in zip(*tables))
    cycles = {(i,j): orbits([tables[i].index(v) for v in tables[j]])
              for i in range(n) for j in range(n) if i != j}
    counts = Counter()
    goal = target(n)
    checked = 0
    for other in permutations(range(1,n)):
        order = (0, *other)
        layers = tuple(cycles[i,j] for i,j in zip(order, other))
        checked += layer_checks(n, layers)
        f = antichains(n, layers)
        assert all(x <= y for x, y in zip(f, goal))
        counts[sum(f)] += 1
        if m == 2:
            assert (f == goal) == flag(order)
    print("order", n, "cyclic factor", m, "orders starting at zero", sum(counts.values()),
          "intervals", checked, "max", max(counts), "attainers", counts[max(counts)])
    if m == 2:
        assert max(counts) == sum(goal)
        assert n * counts[max(counts)] == 2**(n-1) * prod(
            2**j - 1 for j in range(1,n.bit_length()))


def flag(order):
    n = len(order)
    r = 2
    while r <= n:
        sub = {u ^ order[0] for u in order[:r]}
        if any(a ^ b not in sub for a in sub for b in sub):
            return False
        for i in range(0,n,r):
            if sub != {u ^ order[i] for u in order[i:i+r]}:
                return False
        r *= 2
    return True


def runs():
    for n in (2,4,8,16,32):
        steps = [orbits([i ^ r ^ (r-1) for i in range(n)]) for r in range(1,n)]
        layer_checks(n, steps)
        poly = antichains(n, steps)
        assert poly == target(n)
        print("canonical", n, sum(poly), poly)
    for n in (2,4,8):
        for j in range(1,n.bit_length()):
            abelian(n, 1 << j)


if __name__ == "__main__":
    runs()
