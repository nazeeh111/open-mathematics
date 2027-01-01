"""Independent literal comparisons for ordinary and group-compressed words."""

from collections import Counter
from itertools import product
from random import Random

from transport_copies import Copies, check
from transport_words import Group, Rope


def simple_reduce(d, atoms):
    # Reduce a leftmost available pair, deleting any vanishing syllable.
    work = [(i, u % d) for i, u in atoms if u % d]
    while True:
        for k in range(1, len(work)):
            i, v = work[k - 1]
            j, w = work[k]
            if i == j:
                t = (v + w) % d
                work[k - 1 : k + 1] = [(i, t)] if t else []
                break
        else:
            return tuple(work)


def literal(r, w):
    check(r.length[w] < 20000)
    return tuple(r.letter(w, j) for j in range(r.length[w]))


def assemble(r, atoms, rng):
    parts = [r.literal(a) for a in atoms]
    while len(parts) > 1:
        i = rng.randint(0, len(parts) - 2)
        parts[i : i + 2] = [r.join(*parts[i : i + 2])]
    return parts[0] if parts else 0


def strings(rng, stats):
    for n in range(1, 9):
        for x in product((0, 1), repeat=n):
            r = Rope()
            a, b = assemble(r, x, rng), assemble(r, x, rng)
            check(r.same(a, b))
            stats["same"] += 1
            for j in range(n):
                y = x[:j] + (1 - x[j],) + x[j + 1 :]
                check(not r.same(a, assemble(r, y, rng)))
                stats["different"] += 1
    for _ in range(90):
        x = tuple(rng.randrange(5) for _ in range(rng.randint(1, 144)))
        r = Rope()
        a = assemble(r, x, rng)
        for _ in range(6):
            i, j = sorted((rng.randint(0, len(x)), rng.randint(0, len(x))))
            part = r.slice(a, i, j)
            check(r.length[part] == j - i and r.height[part] <= r.height[a])
            check(literal(r, part) == x[i:j])
            check(r.same(part, assemble(r, x[i:j], rng)))
            stats["slices"] += 1
    print(dict(stats), flush=True)


def groups(rng, stats):
    for d in (2, 3, 4, 5, 7, 2**4096 + 1):
        for _ in range(140):
            x = [
                (rng.randrange(2), rng.randrange(1, d))
                for _ in range(rng.randint(2, 48))
            ]
            g = Group(d)
            r = g.rope
            a, b = assemble(r, x, rng), assemble(r, x, rng)
            direct = simple_reduce(d, x)
            check(direct == literal(r, g.reduce(a)))
            check(g.equal(a, b) and g.equal(g.reduce(b), a))
            check(g.reduce(r.join(a, g.inverse(b))) == 0)
            stats["group reductions"] += 1
    print(dict(stats), flush=True)


def astronomical(stats):
    for m in (9, 17, 45):
        n = 2**m + 3
        g = Group(5)
        r = g.rope
        a, b = g.step(0, 1), g.step(1, 2)
        x = r.power(r.join(a, b), n)
        y = r.combine((a, r.power(r.join(b, a), n - 1), b))
        check(r.same(x, y))
        j = n + 2
        bad = r.combine((r.slice(y, 0, j), g.step(j % 2, 4), r.slice(y, j + 1, 2 * n)))
        check(not r.same(x, bad))
        check(g.reduce(r.join(g.inverse(x), y)) == 0)
        check(g.reduce(r.join(g.inverse(x), bad)) != 0)
        stats["large reductions"] += 1
    for m in (64, 192, 1200):
        n = 1 << m
        data = [(1, None, "a"), (1, None, "b"), (n - 2, 0, None)]
        ct = Copies(data, stats)
        r = Rope()
        handle = ct.grammar(r)
        check(r.length[handle] == n and r.height[handle] <= 2 * (m + 1))
        check(r.letter(handle, n - 2) == "a" and r.letter(handle, n - 1) == "b")
        stats["large copies"] += 1
    print(dict(stats), flush=True)


if __name__ == "__main__":
    rng = Random(5500)
    stats = Counter()
    strings(rng, stats)
    groups(rng, stats)
    astronomical(stats)
    print("PASS")
