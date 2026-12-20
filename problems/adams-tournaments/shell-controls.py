"""Check one completion directly and locate the scope of the new criterion."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Enable assertions")
here = Path(__file__).resolve().parent

def make():
    # Outgoing core rows followed by terminals and three exterior vertices.
    g = [2, 4, 9, 3, 15]+[31 ^ h for h in (1, 1, 1, 7, 11, 14)]+[31]*3
    for i in range(4):
        for b in range(5, 11):
            if not (g[b] >> i & 1):
                g[i] |= 1 << b
    for i in range(9):
        for d in (1, 2, 4, 6):
            g[5+i] |= 1 << (5+(i+d) % 9)
    return g


def labels(mask):
    while mask:
        a = mask & -mask
        yield a.bit_length()-1
        mask ^= a


def properties(g):
    n = len(g)
    allv = (1 << n)-1
    assert all(0 <= a <= allv and not (a >> i & 1) for i, a in enumerate(g))
    assert all(((g[i] >> j) ^ (g[j] >> i)) & 1 for i, j in combinations(range(n), 2))
    assert all(g[i] & ~(g[j] | 1 << j) for i in range(n) for j in labels(g[i]))
    k, cut = n, n*n
    for s in range(1, allv):
        nbr = e = 0
        module = True
        for i, row in enumerate(g):
            if s >> i & 1:
                nbr |= row
                e += (row & ~s).bit_count()
            elif row & s not in (0, s):
                module = False
        assert s.bit_count() == 1 or not module
        if (nbr | s) != allv:
            k = min(k, (nbr & ~s).bit_count())
        if 3 <= s.bit_count() <= n-3:
            cut = min(cut, e)
    assert k == 4 and cut >= 8
    print("prime, connectivity", k, "minimum cut with both shores >= 3", cut,
          "every arc has a shortcut")


def compressed(g, required, start, target):
    @lru_cache(None)
    def visit(v, free):
        if v == target:
            return int(not (required & free))
        return sum(visit(w, free ^ (1 << w)) for w in labels(g[v] & free))
    return visit(start, ((1 << len(g))-1) ^ (1 << start))


def records(g):
    # Write the actual exterior paths as ordered tuples. Unlike the
    # universal calculation, these are the assignments in this graph.
    initial = [r & 2047 for r in g[:11]]

    def attach(b, free, adj, required):
        if b == 11:
            yield tuple(adj), required
            return
        yield from attach(b+1, free, adj, required)
        for k in range(1, len(free)+1):
            for path in permutations(sorted(free), k):
                if all(g[i] >> j & 1 for i, j in zip((b,)+path, path)):
                    new = adj.copy()
                    new[b] = g[path[-1]] & 2047 & ~(1 << b)
                    yield from attach(b+1, free-set(path), new, required | (1 << b))

    return Counter(attach(5, {11, 12, 13}, initial, 0))


def completion():
    g = make()
    properties(g)
    lines = (here/"shell-direct.txt").read_text().splitlines()
    first = lines[0].split()
    assert g == list(map(int, first[3:]))
    base = int(first[1])
    after = {}
    for line in lines[1:-1]:
        i, j, c = map(int, line.split())
        assert g[i] >> j & 1 and (i, j) not in after
        after[i, j] = c
    assert len(after) == 91 and sum(c < base for c in after.values()) == int(lines[-1].split()[1])
    assert "6 0 1 1 1 7 11 14 2" in (here/"shell-choices.txt").read_text().splitlines()
    counts = records(g)
    print("assignments", sum(counts.values()), "distinct compressed records", len(counts))
    for head in range(4):
        gains = losses = 0
        margins = []
        for (rows, required), num in counts.items():
            forward = compressed(rows, required, 4, head)
            backward = compressed(rows, required, head, 4)
            gains += num*forward
            losses += num*backward
            margins.append(forward-backward)
        if head == 1:
            assert max(margins) <= 0
        assert base+gains-1-losses == after[4, head]
        print("head", head, "forward", gains, "return", losses, "after", after[4, head],
              "largest record difference", max(margins))


def wrong_choice():
    # All twelve internal ordered pairs set to one. This is a Boolean
    # test input in the relaxation, without the tournament restrictions.
    g = [2, 4, 9, 3, 15]
    for b, h in enumerate((1, 7, 10, 15), 5):
        g.append((31 ^ h if b == 5 else 31) | (480 ^ (1 << b)))
        for i in labels(h):
            g[i] |= 1 << b
    required = 14 << 5
    counts = [(compressed(g, required, 4, y), compressed(g, required, y, 4))
              for y in (1, 3)]
    assert counts == [(828, 810), (898, 968)]
    print("relaxed control, forward and return for heads 1 and 3", counts)


def basins():
    get = run_path(str(here/"separator-side-check.py"))["data"]
    for n in (18, 27):
        g, base, delta = get(n)
        for dual in (0, 1):
            if dual:
                g = [row ^ ((1 << n)-1) ^ (1 << i) for i, row in enumerate(g)]
                delta = {(j, i): d for (i, j), d in delta.items()}
            degree = [a.bit_count() for a in g]
            print("order", n, "converse", dual, "base", base,
                  "root triangle changes", *(delta[i, j] for i, j in sorted(delta) if i < 3 and j < 3))
            assert all(d > 0 for (i, j), d in delta.items() if i < 3 and j < 3)
            for x, row in enumerate(g):
                if degree[x] != min(degree):
                    continue
                out = list(labels(row))
                b = set().union(*(set(labels(g[v])) for v in out))-set(out)-{x}
                source = [v for v in out if (g[v] & row).bit_count() == len(out)-1]
                internal = [(u, v) for u in out for v in out if g[u] >> v & 1 and
                            not g[u] & ~(g[v] | 1 << v) and g[v] & ~g[u]]
                assert all(degree[v] >= degree[x] for v in out)
                if n == 18:
                    assert len(out) == 3 and len(source) == 1 and delta[x, source[0]] < 0
                else:
                    assert len(out) == 4 and len(b) > 6 and not source and not internal
                print("tail", x, "degree", len(out), "second", len(b), "source", source,
                      "internal shortcuts absent with return", internal,
                      "after by head", [(v, base+delta[x, v]) for v in out])


if __name__ == "__main__":
    completion()
    wrong_choice()
    basins()
