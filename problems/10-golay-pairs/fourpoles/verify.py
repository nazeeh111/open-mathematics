"""Full replay of the obstruction for four nondyadic rotations at odd part 85."""

from collections import Counter
from math import prod
from mirrors import (
    allwords,
    basis,
    initial,
    odd,
    packing,
    residue,
    signed,
    simple,
    column,
)
from paired import paired
from intervals import cases
from delays import unpack, intersect, comparable, residual, evaluation


def score(word, rays, den, wt):
    a, b = column(word, packing(rays)[2])
    terms = Counter(abs(x) for row in (a, b) for x in row.values())
    assert sum(x * x * n for x, n in terms.items()) == wt * den**2
    if sum(terms.values()) + terms[den] < 2 * wt:
        return False
    for u in (1, 3, 5, 7, 15, 33, 77, 161):
        if (
            sum(abs((u * x + den) % (2 * den) - den) * n for x, n in terms.items())
            < wt * den
        ):
            return False
    return a, b


def possible(word, rays, den, wt):
    out = score(word, rays, den, wt)
    if not out:
        return set()
    if all(abs(x) == den for row in out for x in row.values()):
        return {rays}
    high = packing(rays)[1]
    best = None
    for row in out:
        for x, c in row.items():
            if abs(c) == den:
                continue
            alternatives = []
            for y in row:
                if not comparable(x, y, high):
                    alternatives.append(y)
                    if best and len(alternatives) >= len(best):
                        break
            if not alternatives:
                return set()
            if not best or len(alternatives) < len(best):
                best = alternatives
                key = x
    success = set()
    for y in best:
        child = intersect(
            rays, tuple(a - b for a, b in zip(unpack(key, rays), unpack(y, rays)))
        )
        if child:
            success.update(possible(word, child, den, wt))
    return success


def solve(specs):
    counts = Counter()
    weights = Counter()
    for j, (i, d, l, r, w, pairs, rays, tests, wt, blocks) in enumerate(cases(specs)):
        count = Counter()
        D = prod(x.denominator for x in w)
        cache = {}
        piv = basis(rays)
        ok = []
        for word in signed(w, pairs):
            count["signs"] += 1
            if not evaluation(word, D) or any(
                not evaluation(word[x : y + 1], q) for x, y, q in tests
            ):
                continue
            count["eval"] += 1
            key = residue(word, piv)
            if key not in cache:
                cache[key] = bool(score(word, rays, D, wt))
            if not cache[key]:
                continue
            count["score"] += 1
            for c in residual(rays, word, tests):
                count["resid"] += 1
                for s in possible(word, c, D, wt):
                    count["survives"] += 1
                    ok.append((word, s))
        print(
            "factor",
            j,
            i,
            "".join(map(str, d)),
            l,
            r,
            wt,
            *(count[k] for k in ("signs", "eval", "score", "resid", "survives")),
        )
        if ok:
            weights[wt] += len(ok)
            assert wt in (5, 10)
            print("witness", j, len(ok), ok[0])
        counts.update(count)
    print("summary", j + 1, sorted(counts.items()), sorted(weights.items()))


def check_cuts(specs):
    # At a free gap the pieces must be integral at the odd primes.
    # For 40 and 58 use the local cut and reflection proof. When there is no free
    # gap, both exterior words are invertible at the odd primes.
    checked = 0
    for i, d, g, links, eq, free in specs:
        if not free or i in (40, 58):
            continue
        rays = initial(len(g) - 1, eq)
        assert rays
        gaps = packing(rays)[2]
        for word in signed(g, links):
            for a, b in zip((0,) + tuple(x + 1 for x in free), free + (len(g) - 1,)):
                den = odd(prod(y for x, y in word[a : b + 1]))
                if den == 1:
                    continue
                assert not any(column(word[a : b + 1], gaps[a:b], den))
                checked += 1
    print("odd cuts", checked)


if __name__ == "__main__":
    inputs = list(allwords(4))
    assert len(inputs) == len(set(i for i, *_ in inputs)) == 64
    print("indices with alternatives", *(i for i, *_ in inputs))
    single = list(simple())
    shared = list(paired())
    for name, specs in (("single", single), ("shared", shared)):
        print("cases", name, len(specs))
        check_cuts(specs)
        solve(specs)
