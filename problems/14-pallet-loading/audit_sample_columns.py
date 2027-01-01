"""Independent checks for both planarity-based code bounds and sampled decisions."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import groupby
from random import Random

from sample_columns import need, phase_options, solve


def paint(W, H, a, b, tiles):
    cells = set()
    for x, y, w, h in tiles:
        need(sorted((w, h)) == [a, b] and 0 <= x <= W - w and 0 <= y <= H - h, tiles)
        for i in range(x, x + w):
            for j in range(y, y + h):
                need((i, j) not in cells)
                cells.add((i, j))
    return cells


def brute(W, H, a, b):
    """Exact optimum from the topmost remaining cell. No column recurrence."""
    total = W * H
    options = [[] for _ in range(total)]
    for w, h in ((a, b), (b, a)):
        for y in range(H - h + 1):
            for x in range(W - w + 1):
                bits = sum(1 << (j * W + i) for i in range(x, x + w) for j in range(y, y + h))
                options[bits.bit_length() - 1].append(bits)

    @lru_cache(None)
    def best(free):
        if free.bit_count() < a * b:
            return 0
        top = free.bit_length() - 1
        value = best(free ^ (1 << top))
        for bits in options[top]:
            if free & bits == bits:
                value = max(value, 1 + best(free ^ bits))
                if value == free.bit_count() // (a * b):
                    break
        return value

    return best((1 << total) - 1)


class Union:
    def __init__(self):
        self.up = {}

    def find(self, v):
        while v in self.up:
            v = self.up[v]
        return v

    def join(self, left, right):
        a, b = self.find(left), self.find(right)
        if a != b:
            self.up[b] = a


def nested(word):
    """The stack decoder must recover exactly these ordered equivalence classes."""
    first, last, stack = {}, {}, []
    for i, c in enumerate(word):
        first.setdefault(c, i)
        last[c] = i
    for i, c in enumerate(word):
        if first[c] == i:
            stack.append(c)
        need(stack[-1] == c, word)
        if last[c] == i:
            stack.pop()
    need(not stack)


def audit_graph(H, tiles, vacant, x, tall, mod, compress, K, stats, decode):
    """Construct the stars from the supplied physical prefix for one projection."""
    gaps = {}
    for z in range(x + 1):
        walls = [(j, j + h) for t, j, w, h in tiles if t < z < t + w]
        gaps[z] = [sum(end <= y for _, end in walls) for y in range(H)]

    def star(t, y):
        return t, gaps[t][y]

    zero, all_edges = Union(), Union()
    balance = Counter()
    leaves = {}
    for t, y, w, h in tiles:
        if t > x or h != tall:
            continue
        u = star(t, y)
        balance[u] += h
        if t + w <= x:
            v = star(t + w, y)
            zero.join(u, v)
            all_edges.join(u, v)
            balance[v] -= h
        else:
            leaves[y] = (u, ".")
    internal = []
    for t, y in vacant:
        if t > x:
            continue
        u = star(t, y)
        balance[u] += 1
        if t < x:
            v = star(t + 1, y)
            all_edges.join(u, v)
            balance[v] -= 1
            internal.append((u, v))
        else:
            leaves[y] = (u, "*")
    for u, z in balance.items():
        if u[0]:
            need(z % mod == 0, x, u, z)
    target = [leaves[y] for y in sorted(leaves)]
    coloured = [(zero.find(u), u[0] % mod) for u, k in target if k == "."]
    for u, phase in coloured:
        need(u[0] % mod == phase)
    names = [u for u, phase in coloured]
    count = Counter(names)
    bullets = {zero.find(u) for u, k in target if k == "*"}
    touch = Counter(zero.find(u) for edge in internal for u in edge)
    for u, n in count.items():
        if u != zero.find((0, 0)) and u not in bullets and 2 * tall * n <= mod:
            need(touch[u] >= tall, u, n, x)
    c = len(count)
    nested(names)
    nr = sum(1 for _ in groupby(names))
    need(nr <= max(0, 2 * c - 1))
    d = sum(k == "*" for _, k in target)
    need(c <= 1 + d + 2 * K // tall + 2 * H // mod)
    stats["max current vacancies"] = max(stats["max current vacancies"], d)
    retained = []
    previous = None
    for u, kind in target:
        if kind == ".":
            if compress and previous == u[0] % mod:
                continue
            previous = u[0] % mod
        retained.append((all_edges.find(u), u[0] % mod, kind))
    nested([u for u, _, _ in retained])
    groups = defaultdict(list)
    for u, phase, kind in retained:
        groups[u].append((phase, kind))
    origins = 0
    variation = 0
    for u, group in groups.items():
        if not any(k == "*" for _, k in group):
            origins += 1
            if u != all_edges.find((0, 0)):
                old = sum(typ == "." and all_edges.find(v) == u for v, typ in target)
                need(old and old % mod == 0)
        variation += sum(
            min((i - j) % mod, (j - i) % mod)
            for (i, _), (j, _) in zip(group, group[1:] + group[:1])
        )
    q = H // (tall * mod)
    need(origins <= q + 1, origins, q)
    need(variation <= 2 * len(internal), variation, internal)
    if decode and len(retained) <= 5 and K <= 8:
        vals = tuple(phase for _, phase, _ in retained)
        shape = "".join(kind for _, _, kind in retained)
        need(vals in phase_options(mod, x % mod, shape, K, q), vals, shape)
        stats["code round trips"] += 1
    stats["variation positive"] += int(variation > 0)
    stats["variation sharp positive"] += int(variation and variation == 2 * len(internal))
    stats["interior edges"] += len(internal)
    stats["planar projections"] += 1


def check_layout(W, H, a, b, K, tiles, xs, stats, decode=True):
    cells = paint(W, H, a, b, tiles)
    absent = [(i, j) for i in range(max(xs) + 1) for j in range(H) if (i, j) not in cells]
    need(len(absent) <= K)
    for x in xs:
        audit_graph(H, tiles, absent, x, a, b, True, K, stats, decode)
        audit_graph(H, tiles, absent, x, b, a, False, K, stats, decode)
    return absent


def exercise():
    stats = Counter()
    for a, b, end, low, high in [
        (1, 2, 4, 1, 6),
        (2, 3, 6, 2, 9),
        (2, 5, 5, 3, 9),
        (3, 4, 6, 3, 9),
        (3, 5, 6, 4, 8),
    ]:
        for H in range(1, end + 1):
            for W in range(max(low, H), high + 1):
                opt = brute(W, H, a, b)
                cap = W * H // (a * b)
                for n in range(max(1, cap - 1), cap + 1):
                    K = W * H - a * b * n
                    if K > 8 or (a == 1 and K > 2):
                        continue
                    result = solve(W, H, a, b, n, stats)
                    need((result is not None) == (n <= opt), W, H, a, b, n, result, opt)
                    if result is None:
                        stats["rejected"] += 1
                        continue
                    stats["accepted"] += 1
                    xs, tiles = result
                    need(xs[0] == -1 and xs[-1] == W)
                    need(all(0 < j - i <= a for i, j in zip(xs, xs[1:])))
                    holes = check_layout(W, H, a, b, K, tiles, range(W), stats)
                    counts = Counter(x for x, _ in holes)
                    need(len(holes) == K and all(counts[x] <= K // a for x in xs))
                    stats["skipped expensive"] += sum(t > K // a for t in counts.values())
                    stats["empty side jumps"] += int(xs[1] != 0) + int(xs[-2] != W - 1)
    needle = solve(5, 5, 2, 3, 4, Counter())
    need(needle is not None)
    print("5 x 5 sample columns including sentinels", needle[0], flush=True)
    print("sampled search", dict(sorted(stats.items())), flush=True)


def stress():
    stats = Counter()
    rng = Random(385)
    for a, b in [(1, 2), (2, 3), (2, 5), (3, 4), (5, 7), (2, 17), (5, 23), (7, 19)]:
        for _ in range(60):
            W = rng.randrange(b + 2, 3 * b + 10)
            H = rng.randrange(b, 5 * b + 6)
            x = rng.randrange(W)
            used, tiles, K = set(), [], 0
            for t in range(x + 1):
                for y in range(H):
                    if (t, y) in used:
                        continue
                    options = [(a, b), (b, a)]
                    rng.shuffle(options)
                    if rng.random() <= 0.08:
                        options.clear()
                    for w, h in options:
                        if (
                            t + w <= W
                            and y + h <= H
                            and all((t, j) not in used for j in range(y, y + h))
                        ):
                            tiles.append((t, y, w, h))
                            used.update(
                                (i, j) for i in range(t, t + w) for j in range(y, y + h)
                            )
                            break
                    else:
                        K += 1
            check_layout(W, H, a, b, K, tiles, [x], stats)
            stats["random prefixes"] += 1
    need(stats["variation positive"] > 0)
    print("partial layout stress", dict(sorted(stats.items())), flush=True)


if __name__ == "__main__":
    exercise()
    stress()
