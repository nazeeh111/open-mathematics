"""One erased Boolean value. Exhaust small cases with integer truth tables.

Bit i of a subset names coordinate i. Bit Y of a truth table gives its
value on subset Y, so exactly the low bit is erased. Run from this folder
with python3 -BO erasure.py. Pass --write only to replace erasure.json.
"""
from argparse import ArgumentParser
from functools import cache
from itertools import combinations
import json
from pathlib import Path


def require(test, *evidence):
    if not test:
        raise ValueError(evidence)


def bit(i):
    return 1 << i


def answer(f, x):
    return (f >> x) & 1


def ones(mask):
    while mask:
        i = mask & -mask
        yield i.bit_length() - 1
        mask ^= i


def support(f, n):
    return sum(bit(i) for i in range(n)
               if any(answer(f, x) != answer(f, x ^ bit(i))
                      for x in range(bit(n))))


def recover(get, directions, reverse=False):
    pool = {i: get(i) for i in directions}
    while len(set(pool.values())) > 1:
        a = next(iter(pool))
        b = next(i for i in pool if pool[i] != pool[a])
        value = get(a | b)
        drop = a if (value == pool[a]) != reverse else b
        del pool[drop]
    return next(iter(pool.values()))


def minimax(tables, n):
    # Independent optimal adaptive search. Each state is the set of all
    # functions still possible. The recurrence touches no eliminated index.
    @cache
    def best(pool):
        if all((f ^ pool[0]) & 1 == 0 for f in pool):
            return 0
        options = []
        for x in range(1, bit(n)):
            left = tuple(f for f in pool if not answer(f, x))
            right = tuple(f for f in pool if answer(f, x))
            if left and right:
                options.append(1 + max(best(left), best(right)))
        return min(options)
    return best(tuple(tables))


def fixed(tables, n):
    # Fixed query sets must separate every pair differing at the erased bit.
    differences = sorted({(f ^ g) >> 1 for f in tables if f & 1
                          for g in tables if g & 1 == 0}, key=int.bit_count)
    minimal = []
    for d in differences:
        require(d != 0, n)
        if all(old & d != old for old in minimal):
            minimal.append(d)
    for k in range(bit(n)):
        for query in combinations(range(1, bit(n)), k):
            mask = sum(bit(x - 1) for x in query)
            if all(mask & d for d in minimal):
                return list(query)
    raise ValueError("no fixed experiment")


def table_checks():
    rows = []
    for n in range(1, 5):
        cost = [support(f, n).bit_count() for f in range(bit(bit(n)))]
        for q in range(n):
            tables = [f for f, c in enumerate(cost) if c <= q]
            worst = mistakes = 0
            for f in tables:
                transcript = []

                def read(y):
                    require(0 < y < bit(n), n, q, y)
                    transcript.append(y)
                    return answer(f, y)

                tests = [bit(i) for i in range(q + 1)]
                require(recover(read, tests) == f & 1, n, q, f)
                worst = max(worst, len(transcript))
                mistakes += recover(read, tests, True) != f & 1
            require(worst == 2*q + 1, n, q, worst)
            require((q == 0) == (mistakes == 0), n, q)
            chosen = fixed(tables, n)
            if n == q + 1:
                require(chosen == [x for x in range(1, bit(n)) if x.bit_count() <= 2])
            if n >= 2*q + 1:
                require(len(chosen) == 2*q + 1)
            row = dict(n=n, q=q, juntas=len(tables), worst=worst,
                       reversed_wrong=mistakes, fixed=chosen)
            if n <= 3:
                row["minimax"] = minimax(tables, n)
                require(row["minimax"] == worst, n, q, row)
            rows.append(row)
    return rows


def adversary(n, q):
    # A set of questions is itself encoded by a bit mask. Repetitions
    # give exactly the same states, and are included in the transition test.
    sets = range(1, bit(n))
    masks = range(bit(n))
    all_questions = sum(bit(y) for y in sets)
    hits = [sum(bit(y) for y in sets if y & s) for s in masks]
    cheap = sorted((s for s in masks if s.bit_count() <= q), key=int.bit_count)
    layer = {(0, 0)}
    visited = singletons = need_blockers = 0
    for length in range(2*q + 1):
        following = set()
        for no, yes in sorted(layer):
            witnesses = [s for s in cheap if no & ~hits[s] == 0]
            require(witnesses and all(hits[s] & yes == 0 for s in witnesses), no, yes)
            s = witnesses[0]
            # One arbitrarily chosen member per positive and one hitting
            # coordinate per negative. Keep the latter if selected twice.
            t = seen = r = 0
            for y in ones(yes):
                t |= y & -y
            for y in ones(no):
                active = y & s
                pick = active & -active
                r |= pick & seen
                seen |= pick
            if yes:
                require(s.bit_count() == q and r.bit_count() + q <= no.bit_count())
                need_blockers += bool(hits[t] & no)
            else:
                r = 0
            first = (all_questions | 1) & ~hits[s]
            second = hits[t] & ~hits[r]
            require((r | t).bit_count() <= q and first & 1 and not second & 1)
            require(not (first | second) & no and first & second & yes == yes)
            visited += 1
            singletons += len(witnesses) == 1
            if length == 2*q:
                continue
            for y in sets:
                if any(hits[c] & bit(y) for c in witnesses):
                    following.add((no | bit(y), yes))
                else:
                    following.add((no, yes | bit(y)))
        layer = following
    return dict(n=n, q=q, states_with_length=visited, unique_hit=singletons,
                would_fail_without_blocking=need_blockers)

def first(n, z):
    """Parity of the number of nonempty proper prefixes that are zero."""
    return sum((z & (bit(j) - 1)) == 0 for j in range(1, n)) % 2


def twisted(n, get):
    # Flip both endpoints of first(n, .). The one-bit case is constant.
    if n == 1:
        return 1
    if get(n - 1):
        return twisted(n - 1, get)
    for i in range(n - 2):
        if get(i):
            return i % 2
    return (n - 2) % 2


def variant(n, y, z):
    # Execute the altered strategy without inspecting any unqueried bit.
    order = list(ones(y))
    queries = []

    def read(i):
        require(0 <= i < n and i not in queries)
        queries.append(i)
        return answer(z, i)

    def ordinary(k):
        for i in range(k - 1):
            if read(i):
                return i % 2
        return (k - 1) % 2

    # Remove pairs of trailing unused positions. The first query is
    # the penultimate bit, so a one cancels the last prefix term.
    while n > order[-1] + 1:
        require(n >= order[-1] + 3)
        if read(n - 2):
            return ordinary(n - 1), len(queries)
        if read(n - 1):
            return ordinary(n - 2), len(queries)
        n -= 2
    rest = [i for i in range(n) if not answer(y, i)]
    data = {i: read(i) for i in rest}
    if any(data.values()):
        for i in order[:-1]:
            data[i] = read(i)
        result = first(n, sum(v << i for i, v in data.items()))
    else:
        result = order[0] % 2 ^ twisted(len(order), lambda i: read(order[i]))
    return result, len(queries)


def fib_examples():
    a, b = 1, 1
    records = []
    for n in range(1, 11):
        a, b = b, a + b
        total = cost = even_fail = 0
        eligible = 0
        for y in range(1, bit(n)):
            order = list(ones(y))
            if (n - 1 - order[-1]) % 2:
                continue
            eligible += 1
            odd = all((j - i) % 2 for i, j in zip(order, order[1:]))
            bad = 0
            for z in range(bit(n)):
                actual, used = variant(n, y, z)
                cost = max(used, cost)
                expected = first(n, z) ^ (z in (0, y))
                bad += actual != expected
                if bad and not odd:
                    break
            if odd:
                require(bad == 0, n, y, bad)
                total += 1
            else:
                even_fail += bool(bad)
        require(total == b - 1 and cost == n - 1 and total + even_fail == eligible)
        records.append(dict(n=n, witnesses=total, depth=cost,
                            failed_extension_to_even_gaps=even_fail))
    return records


def independent_depths():
    # Compute optimal depth from the truth table by trying every root.
    @cache
    def optimum(n, f):
        if f in (0, bit(bit(n)) - 1):
            return 0
        def split(i, b):
            return sum(answer(f, (x % bit(i)) | (b << i) | (x >> i << (i + 1))) << x
                       for x in range(bit(n - 1)))
        return 1 + min(max(optimum(n-1, split(i, b)) for b in (0, 1)) for i in range(n))
    result = []
    for n in range(1, 7):
        base = sum(first(n, z) << z for z in range(bit(n)))
        require(optimum(n, base) <= n-1)
        neighbors = []
        for y in range(1, bit(n)):
            indices = list(ones(y))
            feasible = optimum(n, base ^ 1 ^ bit(y)) <= n-1
            if feasible:
                neighbors.append(y)
            predicted = ((n - 1 - indices[-1]) % 2 == 0 and
                         all((j-i) % 2 for i, j in zip(indices, indices[1:])))
            require(feasible == predicted, n, y)
        result.append(neighbors)
    return result


def expansion():
    # In a two-row grid a positive graph is just a nonempty subset of
    # four edges. Input x determines its first set bit i, if one exists.
    # Return 1 iff i exists and every present edge has index i.
    def label(x, g):
        if not x:
            return 0
        return int(g & ~(x & -x) == 0)

    def exact(g):
        require(0 < g < 16)
        if g.bit_count() > 1:
            return 0
        j = g.bit_length() - 1
        t = [j, 0, 1]
        for i in reversed(range(j)):
            t = [i, t, 0]
        return t

    def evaluate(t, x):
        while isinstance(t, list):
            t = t[1 + answer(x, t[0])]
        return t

    def compose(leaves):
        def read(g):
            if g in leaves:
                return leaves[g]
            raise LookupError(g)
        try:
            return recover(read, [1, 2, 4, 8])
        except LookupError as stop:
            g = stop.args[0]
        def splice(t):
            if isinstance(t, int):
                return compose({**leaves, g: t})
            return [t[0], splice(t[1]), splice(t[2])]
        return splice(exact(g))

    def stats(t):
        if isinstance(t, int):
            return 1, 0
        a, b = stats(t[1])
        c, d = stats(t[2])
        return a + c, 1 + max(b, d)

    t = compose({})
    examples = 0
    for x in range(16):
        for g in range(1, 16):
            require(evaluate(exact(g), x) == label(x, g))
            examples += 1
        require(evaluate(t, x) == label(x, 0))
    size, depth = stats(t)
    require((size, depth) == (120, 10))
    return dict(yes_examples=examples, leaves=size, depth=depth, tree=t)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(tables=table_checks(),
                  adversary=[adversary(n, q) for n in range(1, 5) for q in range(n)],
                  gaps=fib_examples(), possible_flips=independent_depths(),
                  grid=expansion())
    path = Path(__file__).with_suffix(".json")
    encoded = json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n"
    if args.write:
        path.write_text(encoded, encoding="utf-8")
    require(encoded == path.read_text(encoding="utf-8"))
    for part in ("adversary", "tables", "gaps", "possible_flips"):
        print(part, record[part])
    print("Verified", len(encoded), "bytes, including the expanded grid tree.")


if __name__ == "__main__":
    main()
