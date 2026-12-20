"""Symmetric openings under permutations that commute with reflection."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, product
from math import comb
from pathlib import Path

from covers import image_after
from filters import canon, reflect, representatives
from projections import apply, drop, dual, errors, mark, masks, matchings, read, require, sorts
from suffix import outputs

HERE = Path(__file__).resolve().parent


def first(m, r):
    """The reversal of the minimum on pair i is the maximum on pair sigma[i]."""
    require(0 <= r <= m and (m-r) % 2 == 0, "fixed columns")
    return tuple((i, 2*m-1-(i if i < r else r+((i-r) ^ 1))) for i in range(m))


def second(m, r, unrestricted=False):
    """A state lists the partners of the first m positions. A loop denotes idle."""
    k = 2*m-1
    a = list(range(m))
    mate = [j for _, j in first(m, r)]

    def visit(free, exception):
        if not free:
            yield tuple(a)
            return
        i, *rest = free
        if unrestricted or (exception and i < r):
            a[i] = i
            yield from visit(rest, False)
        if unrestricted or mate[i] != k-i:
            a[i] = k-i
            yield from visit(rest, exception)
        for j in rest:
            sub = [z for z in rest if z != j]
            a[i], a[j] = j, i
            yield from visit(sub, exception)
            if unrestricted or mate[i] != k-j:
                a[i], a[j] = k-j, k-i
                yield from visit(sub, exception)
    yield from visit(list(range(m)), True)


def decode(state):
    m = len(state)
    top = 2*m-1
    mate = state + tuple(top-i for i in reversed(state))
    require(all(mate[mate[i]] == i for i in range(2*m)), "matching")
    return tuple((i, j) for i, j in enumerate(mate) if i < j)


def labels(m, r):
    """Generators of the column permutations commuting with sigma."""
    def swap(indices):
        p = list(range(m))
        for a, b in indices:
            p[a], p[b] = p[b], p[a]
        return tuple(p+[2*m-1-j for j in reversed(p)])
    for j in range(r-1):
        yield swap([(j, j+1)])
    for j in range(r, m, 2):
        yield swap([(j, j+1)])
        if j+2 < m:
            yield swap([(j, j+2), (j+1, j+3)])


@lru_cache(None)
def full(m):
    return 1 if m < 2 else full(m-1) + 2*(m-1)*full(m-2)


def count(m, r):
    """Inclusion-exclusion on repeats. Omit an optional isolated fixed pair."""
    b = (m-r)//2

    def no_repeats(f):
        return sum((-1)**(i+j)*comb(f, i)*comb(b, j)*full(f+2*b-i-2*j)
                   for i in range(f+1) for j in range(b+1))
    return no_repeats(r) + (r*no_repeats(r-1) if r else 0)


def diagrams(m, r):
    gen = tuple(labels(m, r))
    raw = sorted(second(m, r))
    seen = set()
    require(len(raw) == len(set(raw)) == count(m, r), "count of labeled openings")
    for start in raw:
        if start in seen:
            continue
        yield start
        todo = [start]
        seen.add(start)
        for state in todo:
            for f in gen:
                new = tuple(f[state[f[i]]] for i in range(m))
                if new not in seen:
                    todo.append(new)
                    seen.add(new)
    require(seen == set(raw), "bad orbit")


def ordinary(m, prefix):
    """Read the ordinary alternating cycles, starting with a first edge."""
    mates = [list(range(2*m)) for _ in range(2)]
    for p, row in zip(mates, prefix):
        for a, b in row:
            p[a], p[b] = b, a
    rest = set(range(2*m))
    parts = []
    while rest:
        i = min(rest)
        if mates[1][i] == i:
            j = mates[0][i]
            require(mates[1][j] == j, "free path")
            parts.append("S0")
            rest.difference_update((i, j))
            continue
        path = ""
        while i in rest:
            j = mates[0][i]
            path += "0" if i < j else "1"
            rest.remove(i)
            rest.remove(j)
            i = mates[1][j]
        parts.append(canon("C", path))
    return tuple(sorted(parts))


def bracelets(k):
    if k == 1:
        return 1
    def name(x):
        return min(u[i:]+u[:i] for u in (x, x[::-1]) for i in range(k))
    return len({name(s) for s in product(range(2), repeat=k)})


def profiles(maximum):
    """Multisets of colored paths and alternating cycles on mirror pairs."""
    dp = [[0]*(maximum+1) for _ in range(maximum+1)]
    dp[0][0] = 1
    if maximum:
        dp[1][1] = 1

    def insert(length, fixed, choices):
        for _ in range(choices):
            for t in range(length, maximum+1):
                for j in range(fixed, t+1):
                    dp[t][j] += dp[t-length][j-fixed]

    def paths(k):
        return (2**k+2**((k+1)//2))//2
    for h in range(1, maximum//2 + 1):
        insert(2*h, 2, paths(h))
        insert(2*h, 0, paths(h-1)+bracelets(h))
        insert(2*h+1, 1, 2**h)
    return dp


def raw_census(m):
    normal = representatives(2*m)[1]
    counts = profiles(m)[m]
    data = []
    for r in range(m % 2, m+1, 2):
        diagrams_at_r = list(diagrams(m, r))
        require(len(diagrams_at_r) == counts[r], "path and orbit counts differ")
        for state in diagrams_at_r:
            net = (first(m, r), decode(state))
            require(dual(net, 2*m) == net, "wrong reflection")
            tag = ordinary(m, net)
            require(tag == reflect(tag), "wrong ordinary type")
            data.append((r, normal.index(tag)+1, net))
    print("First two layers", 2*m, counts[m%2::2], len(data), len({i for _, i, _ in data}),
          "labeled", sum(count(m, r) for r in range(m%2, m+1, 2)), flush=True)
    return data


def order_graph(n, net, inputs):
    """All ordered inequalities on the output set, with coordinate colors."""
    cols = apply(net, inputs)
    graph = tuple(tuple((x & ~y) == 0 for y in cols) for x in cols)
    lower = tuple(sum(z) for z in zip(*graph))
    upper = tuple(sum(z) for z in graph)
    colors = tuple(zip(lower, upper))
    return graph, colors


@lru_cache(None)
def first_words(pairing):
    data = {0}
    for i, j in pairing:
        data = {x | z for x in data for z in (0, 1 << j, (1 << i) | (1 << j))}
    return data


def signature(n, info):
    g, col = info
    rev = n-1
    return sorted((col[i], col[rev-i], g[i][rev-i],
                   tuple(sorted(col[k] for k in range(n) if g[i][k])),
                   tuple(sorted(col[k] for k in range(n) if g[k][i]))) for i in range(n))


def move(x, perm):
    return sum(((x >> i) & 1) << j for i, j in enumerate(perm))


def same_image(n, X, Y, f):
    cut = n//2
    lo = [move(x, f[:cut]) for x in range(1 << cut)]
    hi = [move(x, f[cut:]) for x in range(1 << cut)]
    return len(X) == len(Y) and all((lo[x % (1 << cut)] | hi[x >> cut]) in Y for x in X)


def equivalent(n, P, Q, first_info, second_info):
    """Search only among permutations that commute with reversal."""
    top = n-1
    g, u = first_info
    h, v = second_info
    placed = {}
    options = {i: [j for j in range(n)
                   if u[i] == v[j] and u[top-i] == v[top-j] and
                   g[i][top-i] == h[j][top-j] and g[top-i][i] == h[top-j][j]]
               for i in range(n//2)}

    def bits(pair):
        return image_after(first_words(pair[0]), pair[1])

    full = []

    def rec(free):
        if not free:
            if not full:
                full.extend([bits(P), bits(Q)])
            f = tuple(placed[i] for i in range(n))
            if same_image(n, *full, f):
                return f
            return None
        used = set(placed.values())
        choices = {}
        for i in free:
            choices[i] = [j for j in options[i]
                          if j not in used and all(g[i][a] == h[j][b] and
                                                 g[a][i] == h[b][j]
                                                 for a, b in placed.items())]
            if not choices[i]:
                return None
        i = min(free, key=lambda k: (len(choices[k]), k))
        for j in choices[i]:
            placed[i], placed[top-i] = j, top-j
            result = rec(free-{i})
            if result is not None:
                return result
            del placed[i], placed[top-i]
        return None
    return rec(set(range(n//2)))


def reduced(m, data):
    n = 2*m
    inputs = masks(n)
    families = defaultdict(list)
    prior = {}
    pointers = []
    selected = []
    for i, (r, k, P) in enumerate(data):
        info = order_graph(n, P, inputs)
        key = k, tuple(signature(n, info))
        for j in families[key]:
            order = equivalent(n, P, data[j][2], info, prior[j])
            if order is not None:
                pointers.append((i, j, order))
                break
        else:
            prior[i] = info
            selected.append(i)
            families[key].append(i)
    require(len(pointers)+len(selected) == len(data), "reduction size")
    first_words.cache_clear()
    print("Classes", n, len(selected), len(families), "per fixed count",
          sorted(Counter(data[j][0] for j in selected).items()), flush=True)
    return selected, pointers


def mirror_orders(m):
    for q in permutations(range(m)):
        for flags in product((False, True), repeat=m):
            x = [2*m-1-j if b else j for j, b in zip(q, flags)]
            yield tuple(x+[2*m-1-i for i in reversed(x)])


def small_shape(m, data, left):
    n = 2*m
    closed = [row for row in matchings(range(n)) if (row,) == dual((row,), n)]
    free_states = {decode(s) for s in second(m, m, True)}
    require(set(closed) == free_states, "unrestricted symmetry generation")
    labels_ok = {r: {decode(s) for s in second(m, r)} for r in range(m % 2, m+1, 2)}

    # Compare the output-set classification with all equivariant permutations.
    transforms = list(mirror_orders(m))
    all_images = set()
    for _, _, net in data:
        X = outputs(n, net)
        signature1 = min(tuple(sorted(move(x, p) for x in X)) for p in transforms)
        all_images.add(signature1)
    require(len(all_images) == len(left), "wrong size after equivalence")

    for top, bottom in product(closed, repeat=2):
        occupied = {v for e in top for v in e}
        row = top + tuple((i, n-1-i) for i in range(m) if i not in occupied)
        r = sum(a+b == n-1 for a, b in row)
        required = first(m, r)
        # Port labels before layer two. Each first edge keeps its orientation.
        p = next(q for q in transforms if tuple(sorted((q[i], q[j]) for i, j in row))
                 == required)
        outmap = list(p)
        edges = []
        for a, b in bottom:
            i, j = p[a], p[b]
            if i > j:
                outmap[a], outmap[b] = j, i
                i, j = j, i
            if (i, j) not in required:
                edges.append((i, j))
        assigned = {v for e in edges for v in e}
        spare = [j for j in range(m) if j not in assigned]
        for i in spare:
            if i >= r:
                edges.append((i, n-1-i))
        fixed = [j for j in spare if j < r]
        for i, j in zip(fixed[::2], fixed[1::2]):
            edges.extend(((i, n-1-j), (j, n-1-i)))
        final = tuple(sorted(edges))
        require(final in labels_ok[r], "not saturated")
        require(tuple(outmap) in transforms, "exit map breaks symmetry")
        actual = {move(x, outmap) for x in outputs(n, (top, bottom))}
        require(outputs(n, (required, final)) <= actual, "failed inclusion")
    print("Symmetric two-layer controls", n, len(closed)**2, flush=True)


def self_dual():
    for n in (4, 6):
        layers = [m for m in matchings(range(n)) if (m,) == dual((m,), n)]
        count = 0
        for seq in product(layers, repeat=3):
            if (0, n-1) not in seq[0]:
                continue
            a = errors(apply(seq, masks(n))).bit_count()
            b = errors(apply(drop(seq, 0), masks(n-1))).bit_count()
            require(a == 2*b, "mirror error identity")
            count += 1
        require(count == (72 if n == 4 else 2400), "control count")
    for n in range(4, 19, 2):
        net = read(n)
        require(sorts(n, net) and dual(net, n) == net, "not a symmetric reference")
        for edge in net[0]:
            if sum(edge) != n-1:
                continue
            y = mark(net, n, edge)
            require(dual(y, n) == y and sorts(n, y), "marked reference")
            high = drop(y, 0)
            core = drop(high, n-2)
            require(sorts(n-1, high) and dual(core, n-2) == core, "bad core")
    print("Error identity and symmetric reference sorters checked.", flush=True)


def exception():
    # Code w followed by its bitwise complement. Test all rotations.
    missed = []
    for h in range(1, 7):
        found = []
        for bits in product("01", repeat=h):
            w = "".join(bits)
            y = w+w.translate(str.maketrans("01", "10"))
            if y in (y+y)[1:-1] or y[::-1] in y+y:
                continue
            found.append(y)
        missed.append(len(found))
    require(missed == [0, 0, 0, 0, 0, 24], "period test")
    z = "000100111011"*2
    require(z[12:] == z[:12] and z[::-1] not in z+z and
            reflect((canon("C", z),)) == (canon("C", z),), "exception")
    print("Periods two through twelve", missed, flush=True)


COUNTS = {4: (4, 4, 2, 2), 6: (12, 6, 4, 4), 8: (52, 20, 9, 12),
          10: (188, 30, 15, 18), 12: (864, 80, 30, 41), 14: (3744, 128, 52, 69),
          16: (18384, 305, 99, 149), 18: (90192, 499, 171, 249)}


def render(data, keep):
    def row(edges):
        return " ".join(f"{a+1},{b+1}" for a, b in edges)
    return "".join(f"{r} {k} | {row(first)} | {row(second)}\n" for i in keep
                   for r, k, (first, second) in [data[i]])


def audit():
    self_dual()
    exception()
    for n, expected in COUNTS.items():
        m = n//2
        data = raw_census(m)
        selected, pointers = reduced(m, data)
        total = sum(count(m, r) for r in range(m % 2, m+1, 2))
        keys = representatives(n)[1]
        fixed = {j for j, key in enumerate(keys, 1) if reflect(key) == key}
        require({i for r, i, net in data} == fixed, "missing mirror type")
        require((total, len(data), len(fixed), len(selected)) == expected,
                "symmetric census")
        if n <= 8:
            small_shape(m, data, selected)
        if n == 18:
            require(Counter(data[i][0] for i in selected) == {1: 167, 3: 79, 5: 3},
                    "wrong first layers")
            require(Counter(data[i][0] for i in range(len(data))) ==
                    {1: 167, 3: 206, 5: 96, 7: 25, 9: 5}, "wrong diagram numbers")
            require(render(data, selected) == (HERE/"mirror.txt").read_text(),
                    "wrong symmetric openings")
    print("All symmetric controls and two-layer counts passed.", flush=True)


if __name__ == "__main__":
    audit()
