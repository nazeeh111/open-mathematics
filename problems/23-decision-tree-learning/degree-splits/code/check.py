"""Independent finite checks for the high-degree split rule.

Run python3 -B check.py and compare stdout to check.json.
No training data or external dependencies are used.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json

from compiler import (any_field, compile_tree, degree, eligible, example,
                      expand, measure, prime_factors, query, restrict)


def transform(values):
    a = list(values)
    stride = 1
    while stride < len(a):
        for i in range(len(a)):
            if i & stride:
                a[i] -= a[i ^ stride]
        stride *= 2
    return {i: z for i, z in enumerate(a) if z}


def truth_tree(mask, k, depth=0, word=0):
    if depth == k:
        return (mask >> word) & 1
    return (depth, truth_tree(mask, k, depth + 1, word),
            truth_tree(mask, k, depth + 1, word | (1 << depth)))


def splits(t, f, H, r, used=0):
    """Check on the actual target. Only the last r tests may be arbitrary."""
    if not isinstance(t, tuple):
        return
    i, left, right = t
    assert not ((used >> i) & 1)
    if measure(t)[0] > r:
        assert (eligible(expand(f), H) >> i) & 1
    for b, child in enumerate((left, right)):
        splits(child, restrict(f, i, b), H, r, used | (1 << i))


def audit(f, n, H, r):
    table = [query(f, x) for x in range(1 << n)]
    assert transform(table) == expand(f)
    t, skipped = compile_tree(f, H, r)
    splits(t, f, H, r)
    d = measure(f)[0]
    tmax = 0
    left = d
    while left > r:
        left = left // H if H > 1 else left - 1
        tmax += 1
    assert measure(t)[0] <= min(n, tmax*d + r)
    correct = sum(query(t, i) == v for i, v in enumerate(table))
    if r:
        assert Fraction(correct, 1 << n) - Fraction(1, 2) >= Fraction(1, 1 << r)
    else:
        assert correct == (1 << n)
    return skipped


def stages():
    checks = skipped = 0
    for mask in range(256):
        f = truth_tree(mask, 3)
        for H, r in product((1, 2, 3), (0, 1, 2, 3)):
            skipped += audit(f, 3, H, r)
            checks += 1
    # A redundant query is on a variable fixed by the previous answer.
    for H, r in product((1, 2, 3), (0, 1, 2)):
        f = (3, (3, truth_tree(77, 3), 0), (3, 1, truth_tree(122, 3)))
        skipped += audit(f, 4, H, r)
        checks += 1
    assert skipped > 0
    return {"compiler_checks": checks, "skips": skipped}


def older():
    truth = sum(1 << i for i in (1, 2, 3, 4, 5, 6, 9, 10))
    f = truth_tree(truth, 4)
    assert eligible(expand(f), 1, 2) == 11

    @lru_cache(None)
    def leaves(t, mode):
        p = expand(t)
        bits = {"binary": eligible(p, 1, 2), "unrestricted": eligible(p, 4),
                "any": any_field(p, 1)}[mode]
        if not bits:
            return 1
        return min(sum(leaves(restrict(t, i, b), mode) for b in range(2))
                   for i in range(4) if bits & (1 << i))

    out = {mode: leaves(f, mode) for mode in ("unrestricted", "binary", "any")}
    assert (out["unrestricted"], out["binary"]) == (9, 10)
    return out


@lru_cache(None)
def shape(status, choices):
    # The same unweighted polynomial covers all positive group lengths.
    def target(x):
        z = [int(c == 0 or (c > 0 and (x >> i) & 1)) for i, c in enumerate(status)]
        return int(all(z)) + 1 - z[choices[x >> 4]]

    return transform(target(x) for x in range(16 * len(choices)))


@lru_cache(None)
def macro(states, choices):
    # One formal variable per remaining AND and one per free address bit.
    # -1 denotes a failed group, 0 an empty product. Other values count
    # free bits. The order within each group does not matter.
    coefficients = shape(tuple(min(1, s) for s in states), choices)
    variables = (*states, *([1] * (len(choices).bit_length() - 1)))
    weights = {s: sum(n for i, n in enumerate(variables) if s >> i & 1)
               for s in coefficients}
    # Distinct nonzero masks expand into distinct sets of raw bits.
    assert not any((s >> i) & 1 for s in coefficients
                   for i, n in enumerate(variables) if n <= 0)
    characteristics = {0} | {p for z in coefficients.values() for p in prime_factors(z)}
    field_data = []
    for p in sorted(characteristics):
        terms = tuple((s, weights[s]) for s, z in coefficients.items()
                      if not p or z % p)
        field_data.append((max((d for _, d in terms), default=0), terms))
    return field_data


def optimum(m, H, budget=0):
    @lru_cache(None)
    def cost(states, choices, free):
        poly = macro(states, choices)
        real = poly[0][0]
        if real == 0:
            return 1
        legal = 0
        for top, terms in poly:
            for s, d in terms:
                if H*d >= top:
                    legal |= s
        values = []
        # Every individual bit still in group j occurs in exactly the
        # monomials containing the corresponding formal variable.
        for j in range(4 + len(choices).bit_length() - 1):
            pay = int((legal & (1 << j)) == 0)
            if pay > free:
                continue
            if j < 4:
                if states[j] <= 0:
                    continue
                def change(n):
                    return states[:j] + (n,) + states[j+1:]
                value = sum(cost(change(n), choices, free-pay)
                            for n in (-1, states[j]-1))
            else:
                value = sum(cost(states, tuple(c for i, c in enumerate(choices)
                                                if ((i >> (j-4)) & 1) == b), free-pay)
                            for b in (0, 1))
            values.append(value)
        return min(values)

    ans = cost((m,)*4, tuple(range(4)), budget)
    return ans, cost.cache_info().currsize


def grouped():
    rows = []
    for m in (1, 2, 3, 4, 5, 6, 8):
        t = example(m)
        assert measure(t) == (4*m+2, 4*(4*m+1))
        # The exact root expansion can also be obtained from the raw tree.
        top = expand(t)
        assert degree(top) == max(4*m, m+2)
        if m >= 3:
            assert any_field(top, 2) == (1 << (4*m)) - 1
        for x in range(1 << 6):
            address = x >> 4
            physical = address << (4*m)
            for i in range(4):
                if (x >> i) & 1:
                    physical |= ((1 << m)-1) << (m*i)
            assert query(t, physical) == int((x & 15) == 15 or not (x >> address) & 1)
        modes = [(4*m+2, 0), (1, 0), (2, 0), (2, 1), (2, 2)]
        results = [optimum(m, h, b) for h, b in modes]
        (unrestricted, top_only, half, spare, spare2) = [r[0] for r in results]
        assert unrestricted <= spare2 <= spare <= half <= top_only
        assert unrestricted <= 4*(4*m+1)
        mandatory = max(0, 4*m-2*(m+2))
        lower = 1 + sum(3*m - j + 1 for j in range(mandatory))
        assert half >= lower
        rows.append({"m": m, "chosen_tree": 4*(4*m+1), "unrestricted": unrestricted,
                     "top": top_only, "half": half, "half_plus_one": spare,
                     "half_plus_two": spare2, "elementary_bound": lower,
                     "states_in_five_runs": sum(r[1] for r in results)})
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    print(json.dumps({**stages(), "four_bits": older(), "groups": grouped()},
                     sort_keys=True, indent=2))
