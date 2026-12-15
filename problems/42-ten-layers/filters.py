"""Generate two-layer filters and check directed output inequalities independently.

A bit describes a first pair in traversal order. 0 means min then max,
1 means max then min. A cycle also joins the two ends. H begins at the
raw first-layer wire and S has both ends unused in the second layer.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
from projections import apply, masks, require


def flip(word):
    return word.translate(str.maketrans("01", "10"))


def canon(kind, bits):
    if kind == "H":
        return "H" + bits
    reverse = flip(bits[::-1])
    if kind == "S":
        return "S" + min(bits, reverse)
    return "C" + min(x[i:] + x[:i] for x in (bits, reverse) for i in range(len(x)))


def reflect(key):
    return tuple(sorted(canon(name[0], flip(name[1:])) for name in key))


def size(name):
    return 2 * (len(name)-1) + int(name[0] == "H")


def pieces(m):
    for k in range(m//2+1):
        for x in product("01", repeat=k):
            b = "".join(x)
            if k >= 2 and "C"+b == canon("C", b):
                yield "C"+b
            if k >= 3 and b[0] != b[-1] and "S"+b == canon("S", b):
                yield "S"+b


def filters(n):
    pool = sorted(pieces(n))

    def fill(r, j, sign, used):
        if r == 0:
            yield tuple(sorted(used))
            return
        for k in range(j, len(pool)):
            tag = pool[k]
            if size(tag) > r:
                continue
            if tag[0] == "S" and sign not in (None, tag[1]):
                continue
            yield from fill(r-size(tag), k, tag[1] if tag[0] == "S" else sign, used + (tag,))

    if n % 2 == 0:
        yield from fill(n, 0, None, ())
        yield from fill(n-2, 0, "closed", ("S0",))
    else:
        for k in range(n//2+1):
            for x in product("01", repeat=k):
                b = "".join(x)
                sign = flip(b[-1]) if b else "closed"
                yield from fill(n-2*k-1, 0, sign, ("H"+b,))


def network(key):
    t = 0
    layer1, layer2 = [], []
    for name in key:
        start = t
        head = name.startswith("H")
        if head:
            t += 1
        walk = []
        for x in name[1:]:
            layer1.append((t, t+1))
            walk.extend((t, t+1) if x == "0" else (t+1, t))
            t += 2
        if head:
            walk.insert(0, start)
        elif name.startswith("C"):
            walk.insert(0, walk.pop())
        else:
            walk = walk[1:-1]
        layer2.extend((min(i, j), max(i, j)) for i, j in zip(walk[::2], walk[1::2]))
    return tuple(layer1), tuple(layer2)


@lru_cache(None)
def component(name):
    """Read every strict inequality directly from the bit-sliced truth table."""
    n = size(name)
    words = apply(network((name,)), masks(n))
    relations = []
    for i, x in enumerate(words):
        for j, y in enumerate(words):
            if i != j and not x & ~y:
                require(x != y, "repeated Boolean output")
                relations.append((i, j))
    return relations


def graph(key):
    n = sum(map(size, key))
    lower, upper = [0]*n, [0]*n
    k = 0
    for name in key:
        for i, j in component(name):
            upper[k+i] |= 1 << (k+j)
            lower[k+j] |= 1 << (k+i)
        k += size(name)
    # Necessary degree tests for an injective, edge-preserving map.
    signature = tuple(sum(lo.bit_count() >= a and hi.bit_count() >= b
                          for lo, hi in zip(lower, upper))
                      for a, b in ((1, 0), (0, 1), (1, 1), (2, 0), (0, 2),
                                   (3, 0), (0, 3)))
    # An embedding sends each connected component into one host component.
    # A histogram of (distance, indegree, outdegree) at each root is also
    # invariant under isomorphism. It only filters, never proves a match.
    features, parts = [], []
    for i in range(n):
        seen = 0
        fringe = 1 << i
        layers = []
        while fringe:
            seen |= fringe
            layers.append(tuple(sorted((lower[j].bit_count(), upper[j].bit_count())
                                       for j in indices(fringe))))
            around = 0
            for j in indices(fringe):
                around |= lower[j] | upper[j]
            fringe = around & ~seen
        features.append(tuple(layers))
        if i == (seen & -seen).bit_length()-1:
            parts.append(seen.bit_count())
    return (lower, upper, signature, sum(v.bit_count() for v in upper),
            sorted(parts), sorted(features))


def indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length()-1
        bits -= bit


def embeds(left, right):
    """Test P(left) -> P(right) by exact search, without structural lemmas."""
    L, U, sig, e, sizes, features = left
    R, V, tau, f, hosts, colors = right
    if e > f or any(x > y for x, y in zip(sig, tau)):
        return False
    n = len(L)
    # With equal numbers of edges any spanning embedding is an isomorphism.
    if e == f and (sig != tau or features != colors):
        return False
    if len(sizes) < len(hosts) or (len(sizes) == len(hosts) and sizes != hosts):
        return False
    possible = {}
    for i in range(n):
        a, b = L[i].bit_count(), U[i].bit_count()
        if (a, b) not in possible:
            possible[a, b] = sum(1 << j for j in range(n) if
                                 R[j].bit_count() >= a and V[j].bit_count() >= b)
    first = [possible[p.bit_count(), q.bit_count()] for p, q in zip(L, U)]

    def go(candidates, free):
        if not free:
            return True
        i = min(indices(free), key=lambda k: candidates[k].bit_count())
        new_free = free ^ (1 << i)
        for j in indices(candidates[i]):
            choices = candidates[:]
            for k in indices(new_free):
                choices[k] &= ~(1 << j)
                if L[i] >> k & 1:
                    choices[k] &= R[j]
                if U[i] >> k & 1:
                    choices[k] &= V[j]
                if not choices[k]:
                    break
            else:
                if go(choices, new_free):
                    return True
        return False
    return go(first, (1 << n)-1)


def representatives(n):
    keys = sorted(filters(n))
    unique = set(keys)
    require(len(keys) == len(unique), f"repeated name at {n}")
    require(all(reflect(k) in unique and reflect(reflect(k)) == k for k in keys),
            "reflection closure")
    return keys, [k for k in keys if k <= reflect(k)]


def conventions():
    """Two ordinary networks separating the two saturation conventions."""
    def image(seq):
        return {tuple(apply([(e,) for e in seq], x)) for x in product((0, 1), repeat=4)}

    first = ((0, 1), (2, 3))
    a = first + ((0, 2), (1, 3))
    b = first + ((0, 3),)
    A, B = image(a), image(b)
    require(len(A) == 6 and len(B) == 8 and A < B, "fixed-label inclusion")
    for q, counts in ((a, [8, 8, 8, 8]), (b, [10, 10, 9])):
        require([len(image(q[:i]+q[i+1:])) for i in range(len(q))] == counts,
                "single deletions")
    extra = image(b+((1, 2),))
    require((1, 0, 1, 1) in extra-B and
            {(u, y, x, v) for u, x, y, v in extra} <= B, "last addition")
    print("Four-wire fixed-label inclusion and invariant rejection checked.", flush=True)


def audit(n):
    keys, reduced = representatives(n)
    graphs = [graph(k) for k in keys]
    for i, a in enumerate(graphs):
        for j, b in enumerate(graphs):
            if i != j:
                require(not embeds(a, b), f"embedding: {keys[i]} into {keys[j]}")
    print(f"{n} wires: {len(keys)} classes, {len(reduced)} after reflection, "
          f"{len(keys)*(len(keys)-1)} ordered nonembeddings", flush=True)
    return keys, reduced


if __name__ == "__main__":
    import sys
    for n in map(int, sys.argv[1:] or (8, 9, 10, 12, 16, 17, 18)):
        keys, reduced = audit(n)
        if n == 18:
            require((len(keys), len(reduced)) == (651, 411), "width 18 mismatch")
            content = "".join(" ".join(k)+"\n" for k in reduced)
            require(Path(__file__).with_name("prefixes.txt").read_text() == content,
                    "prefix list does not match")
