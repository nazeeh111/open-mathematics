"""Binary tests at both ends. Wire i is bit 1 << i, starting at zero."""
from collections import Counter
from itertools import product


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pairs(row):
    return tuple((i, j) for i, j in enumerate(row) if i < j)


def matching(n, edges=()):
    row = list(range(n))
    for i, j in edges:
        require(0 <= i < j < n and row[i] == i and row[j] == j, "invalid matching")
        row[i], row[j] = j, i
    return tuple(row)


def play(x, edges):
    for i, j in edges:
        if x >> i & 1 and not x >> j & 1:
            x ^= 1 << i | 1 << j
    return x


def anchor(n, k):
    """The sorted word with k zeros."""
    return (1 << n) - (1 << k)


def obstruction(p, q, x):
    """Return None if reachable. Otherwise give an inversion or marked ports.

    p and q are mate tuples. A singleton of p has no capacity conflict.
    """
    n = len(p)
    require(len(q) == n and 0 <= x < 1 << n, "width")
    for i, j in pairs(q):
        if x >> i & 1 and not x >> j & 1:
            return "inversion", (i, j)
    # For singles of p use preferred bit zero and one permanently free port.
    side = [int(p[i] < i) for i in range(n)]
    adjacent = [{p[i]} for i in range(n)]
    flexible, free = set(), set()
    for i, j in pairs(q):
        if side[i] == side[j] and (x >> i ^ x >> j) & 1:
            adjacent[i].add(j)
            adjacent[j].add(i)
            flexible.update((i, j))
        elif (x >> i ^ x >> j) & 1:
            free.update((i, j))
    seen = set()
    for i in range(n):
        if i in seen:
            continue
        component = set()
        todo = [i]
        while todo:
            u = todo.pop()
            if u not in component:
                component.add(u)
                todo.extend(adjacent[u])
        seen.update(component)
        if any(p[u] == u for u in component):
            continue
        ends = component - flexible
        if ends and ends.isdisjoint(free) and all((x >> u & 1) != side[u] for u in ends):
            return "marked", tuple(sorted(component))
    return None


def pattern(n, k, h, a, b):
    """Make a word from a one- or two-exchange pattern at boundary k."""
    require(h in (1, 2) and h-1 <= min(a, b) and max(a, b) <= 2, "bad pattern")
    require(a < k and k+b < n, "end of line")
    y = anchor(n, k) ^ (1 << (k-1-a)) ^ (1 << (k+b))
    if h == 2:
        y ^= 1 << (k-1) | 1 << k
    return y


def names(n):
    for k in range(1, n):
        for h in (1, 2):
            for a in range(h-1, min(3, k)):
                for b in range(h-1, min(3, n-k)):
                    yield k, h, a, b


def label(n, y):
    """Use () for an anchor and None for a word no block ending accepts."""
    require(0 <= y < 1 << n, "width")
    k = n-y.bit_count()
    left = y & ((1 << k)-1)
    if not left:
        return ()
    right = anchor(n, k) & ~y
    a = k-(left & -left).bit_length()
    b = right.bit_length()-1-k
    h = left.bit_count()
    if max(a, b) > 2 or h > 2:
        return None
    if h == 2 and not (left >> (k-1) & 1 and right >> k & 1):
        return None
    return k, h, a, b


def histogram(n, weighted):
    result = Counter()
    for x, weight in weighted:
        require(type(weight) is int and weight >= 0, "nonnegative integer weight required")
        result[label(n, x)] += weight
    return result


def block_form(n, v, f):
    """Check two matchings in the block form. Use zero-based edge lists."""
    last = matching(n, f)
    matching(n, v)
    return all(j == i+1 for i, j in f) and all(
        max(i, last[i])+1 == min(j, last[j]) for i, j in v)


# A state is (last block size, incoming links), with full blocks merged.
# Links use distances from the boundary. A full block is represented by ().
def transitions(state, size):
    if state == ():
        yield (), (size, ())
        return
    old, links = state
    available = [i for i in range(old)
                 if all(old-1-i != b for _, b in links)]
    for dest in product(range(-1, size), repeat=len(available)):
        taken = tuple((a, b) for a, b in zip(available, dest) if b >= 0)
        if len({b for _, b in taken}) == len(taken):
            yield taken, (() if len(taken) == size else (size, taken))


def credit(weights, k, state, size, taken):
    """Charge each newly accepted pattern exactly once."""
    old, links = state or (0, ())
    val = weights.get((k+1, 1, 0, 0), 0) if size == 2 else 0
    for a, b in taken:
        val += weights.get((k, 1, a, b), 0)
        if size == 2:
            val += weights.get((k+1, 1, a+1, 0), 0)
        if old == 2:
            val += weights.get((k-1, 1, 0, b+1), 0)
    if len(taken) == 2:
        val += weights.get((k, 2, 1, 1), 0)
    if taken and links:
        (s, port), = links
        (_, t), = taken
        val += weights.get((k-1, 1+port, s+1, t+1), 0)
    return val


def optimum(n, weights):
    """Return minimum missed weight, penultimate pairs and final pairs.

    Weights is a histogram. The optimum ranges over all block endings.
    """
    best = [{} for _ in range(n+1)]
    back = [{} for _ in range(n+1)]
    best[0][()] = weights.get((), 0)
    for k in range(n):
        for state, count in best[k].items():
            for size in range(1, min(2, n-k)+1):
                for taken, nxt in transitions(state, size):
                    gain = count+credit(weights, k, state, size, taken)
                    if gain > best[k+size].get(nxt, -1):
                        best[k+size][nxt] = gain
                        back[k+size][nxt] = k, state, taken
    state = max(best[n], key=best[n].get)
    missed = sum(weights.values())-best[n][state]
    v, f = [], []
    k = n
    while k:
        start, state, taken = back[k][state]
        if k-start == 2:
            f.append((start, start+1))
        v.extend((start-1-a, start+b) for a, b in taken)
        k = start
    v, f = tuple(sorted(v)), tuple(sorted(f))
    require(missed >= 0 and block_form(n, v, f), "bad reconstruction")
    return missed, v, f
