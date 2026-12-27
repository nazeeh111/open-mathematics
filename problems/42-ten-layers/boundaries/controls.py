"""Close all small cut images and compare with direct enumeration of endings."""
from itertools import product
from functools import lru_cache

import certify
from tails import analyze, chain, check, profile, run, unite


@lru_cache(None)
def layers(available):
    if not available:
        return ((),)
    i = available[0]
    out = list(layers(available[1:]))
    for r, j in enumerate(available[1:], 1):
        tail = layers(available[1:r]+available[r+1:])
        out.extend(((i, j),) + part for part in tail)
    return tuple(out)


def maps(n):
    rows = layers(tuple(range(n)))
    return {row: tuple(certify.simulate(n, [[[i+1, j+1] for i, j in row]], w)
                       for w in range(1 << n)) for row in rows}


def table(n, action):
    """One bit per arbitrary ordered pair of matchings, including idles."""
    goal = [chain(n, n-x.bit_count()) for x in range(1 << n)]
    totals = [0] * (1 << n)
    for index, (a, b) in enumerate(product(action.values(), repeat=2)):
        for x, y in enumerate(a):
            if b[y] == goal[x]:
                totals[x] |= 1 << index
    return totals


def exists(rows, words):
    possible = -1
    for w in words:
        possible &= rows[w]
    return bool(possible)


def inspect(n, words, direct, data=None):
    chosen, tests = analyze(profile(n, words) if data is None else data)
    check((chosen is not None) == exists(direct, words), "wrong two-row result")
    if chosen is not None:
        check(all(run(run(x, chosen[0]), chosen[1]) == chain(n, n-x.bit_count())
                  for x in words), "bad constructed finish")
        return 1
    core = set()
    data = []
    for base, i, j in tests:
        a, b = 1 << i, 1 << j
        core.update((base, base | a, base | b, base | a | b))
        data.append((n-1-base.bit_count(), a | b))
    check(core <= words and not exists(direct, core), "insufficient square witness")
    check(certify.impossible(n, data), "implication graph remains satisfiable")
    check(len(tests) <= n+3, "square count")
    core.difference_update(chain(n, k) for k in range(n+1))
    check(len(core) <= n+21 and not exists(direct, core), "unsorted word bound")
    return 0


def closure(n):
    """Closure under a single comparison includes prefixes of every length."""
    action = maps(n)
    gates = [a for row, a in action.items() if len(row) == 1]
    full = frozenset(range(1 << n))
    todo, seen = [full], {full}
    direct = table(n, action)
    yes = 0
    while todo:
        words = todo.pop()
        yes += inspect(n, words, direct)
        for a in gates:
            new = frozenset(a[w] for w in words)
            if new not in seen:
                seen.add(new)
                todo.append(new)
    print(f"Width {n} has {len(seen)} images, {yes} with a two-layer finish")
    return len(seen), yes


def marked():
    n = 6
    action = maps(n)
    direct = table(n, action)
    base = action[((0, 5), (1, 2), (3, 4))]
    pin_a = {w for w in base if not w & 1}
    pin_b = {w for w in base if w & (1 << 5)}
    check(pin_a | pin_b == set(base), "first pair")
    yes = count = incompatible = 0
    seen = set()
    for a, b in product(action.values(), repeat=2):
        left = frozenset(b[a[x]] for x in pin_a)
        right = frozenset(b[a[x]] for x in pin_b)
        if (left, right) in seen:
            continue
        seen.add((left, right))
        u = profile(n, left)
        v = profile(n, right)
        x = inspect(n, left, direct, u)
        y = inspect(n, right, direct, v)
        both = inspect(n, left | right, direct, unite(u, v))
        yes += both
        incompatible += x and y and not both
        count += 1
    check(incompatible > 0, "joint test was never decisive")
    print(f"Marked width 6 has {len(action)**2} continuations, {count} image pairs, "
          f"{yes} joint and {incompatible} incompatible successes")
    return count, yes, incompatible


if __name__ == "__main__":
    for n in range(2, 6):
        closure(n)
    marked()
