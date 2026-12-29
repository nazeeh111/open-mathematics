"""Checks independent of the nested learner's decomposition routine."""
import json
from functools import lru_cache
from itertools import combinations
from repair_learner import bits, subsets, evaluate
from nested import nested, power_words, certified, find_split


def monotone_tables(n):
    if n == 0:
        yield (0,)
        yield (1,)
        return
    lower = list(monotone_tables(n-1))
    for a in lower:
        for b in lower:
            if all(i <= j for i, j in zip(a, b)):
                yield a+b


def deposit(x, mask):
    return sum(i for j, i in enumerate(bits(mask)) if x >> j & 1)


def compress(x, mask):
    return sum(1 << j for j, i in enumerate(bits(mask)) if x & i)


def fix(v, mask, pins):
    return tuple(v[pins | deposit(x, mask)] for x in range(1 << mask.bit_count()))


@lru_cache(None)
def least(v):
    """Minimize the defining expression over every split of the truth table."""
    if v[0] == v[-1]:
        return 0
    n = len(v).bit_length()-1
    u = (1 << n)-1
    ans = n
    for a in range(1, u):
        b = u ^ a
        # Try all nontrivial product partitions and neutral constants.
        for high in (True, False):
            x = fix(v, a, b if high else 0)
            y = fix(v, b, a if high else 0)
            op = min if high else max
            if all(z == op(x[compress(i, a)], y[compress(i, b)])
                   for i, z in enumerate(v)):
                ans = min(ans, least(x)+least(y))
        # Try every set of control positions.
        if a.bit_count() >= ans or v[b] or not v[a]:
            continue
        live = {z: r for z in subsets(a) if (r := fix(v, b, z))[0] != r[-1]}
        if any(not (x & ~y) and live[x] != live[y] for x in live for y in live):
            continue
        ans = min(ans, a.bit_count()+max((least(h) for h in live.values()), default=0))
    return ans


def verify_tree(t, n, d, ask):
    assert certified(t, ask, (1 << n)-1, d)
    assert all(evaluate(t, x) == ask(x) for x in range(1 << n))
    seen = set()

    def walk(node):
        if type(node) is bool:
            return 1, 0
        assert id(node) not in seen  # no shared subtrees
        seen.add(id(node))
        a, b = walk(node[1])
        e, f = walk(node[2])
        return a+e, max(b, f)+1
    count, height = walk(t)
    assert height <= d and count <= 1 << d
    return {"leaves": count, "depth": height, "words": 1 << n}


def census():
    out = dict(tables=0, budgets=0, promised=0, extra=0, costs={}, labels=0)
    for n in range(5):
        for v in monotone_tables(n):
            d0 = least(v)
            out["tables"] += 1
            key = str(d0)
            out["costs"][key] = out["costs"].get(key, 0) + 1
            for d in range(n+1):
                out["budgets"] += 1
                t = nested(n, d, v.__getitem__)
                if d >= d0:
                    assert t is not None, (d, v)
                    out["promised"] += 1
                elif t is not None:
                    out["extra"] += 1
                if t is not None:
                    out["labels"] += verify_tree(t, n, d, v.__getitem__)["words"]
    assert out["tables"] == 199
    return out


def switches(x, first, last):
    return first if x & 3 == 1 else (last if x & 3 == 2 else (x & 3) == 3)


def small(x):
    return switches(x, bool(x & 4), bool(x & 8))


def products(x):
    return small(x) and small(x >> 4)


def two_levels(x):
    return switches(x, products(x >> 2), small(x >> 2) or small(x >> 6))


def check_examples():
    results = {}
    for n, d, ask in [(4, 3, small), (8, 6, products), (10, 8, two_levels)]:
        meta = {}
        t = nested(n, d, ask, meta)
        results[ask.__name__] = {**verify_tree(t, n, d, ask), **meta}
    assert results['products']['products'] > 0
    assert results['two_levels']['choices'] > 0 and results['two_levels']['products'] > 0
    return results


def fields():
    tests = 0
    for n, r in ((6, 3), (7, 4)):
        family = set(power_words(n, r))
        for pos in combinations(range(n), r):
            mask = sum(1 << j for j in pos)
            assert {x & mask for x in family} == set(subsets(mask))
            tests += 1
    assert find_split(15, small, range(16)) == (15, None, None)
    assert find_split(255, products, range(256)) == (255, 15, True)
    return tests


if __name__ == '__main__':
    print(json.dumps({"census": census(), "examples": check_examples(),
                      "field_tests": fields()}, sort_keys=True, indent=2))
