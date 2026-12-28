"""Small instances of the seed, tuple and pair arguments in probes.tex.

The fields and the candidate sets are fully enumerated at the sizes below.
The full theorem uses larger tensor dimension and asymptotic parameters.
"""
from itertools import combinations, product


def check(test, where):
    if not test:
        raise ValueError(where)


def multiplication(order, modulus):
    """Binary polynomial basis with the low bit as constant coefficient."""
    def times(a, b):
        v = 0
        while b:
            if b & 1:
                v ^= a
            a <<= 1
            if a & order:
                a ^= modulus
            b >>= 1
        return v
    rows = [[times(a, b) for b in range(order)] for a in range(order)]
    for a in range(1, order):
        check(sorted(rows[a]) == list(range(order)), "reducible modulus")
    return rows


def seed():
    """A whole family of bilinear messages, with a missing row and false lists."""
    p = 16
    field = range(p)
    mul = multiplication(p, 0x13)
    # P(x,y) = a + b*x + c*y + d*x*y. An axis word is its intercept and slope.
    def vertical(m, x):
        a, b, c, d = m
        return a ^ mul[b][x], c ^ mul[d][x]

    def horizontal(m, y):
        a, b, c, d = m
        return a ^ mul[c][y], b ^ mul[d][y]

    def evaluate(line, z):
        return line[0] ^ mul[line[1]][z]

    # Independently selecting words on x=0 and x=1 generally produces
    # combinations which cannot pass all other masks at once.
    genuine = [(a, a ^ 3, mul[a][5], a ^ 7) for a in range(p)]
    seeds = [{vertical(m, x) for m in genuine} for x in (0, 1)]
    lists = [{horizontal(m, y) for m in genuine} for y in field]
    missing = 14
    lists[missing].clear()
    predictions = {}
    fallbacks = 0
    for index in product(*map(sorted, seeds)):
        table = []
        for y in field:
            if y == missing:
                table.append(None)
                continue
            matches = [l for l in lists[y] if
                       all(evaluate(l, x) == evaluate(index[x], y) for x in (0, 1))]
            check(len(matches) <= 1, "separation on two intersections")
            fallbacks += int(not matches)
            table.append(matches[0] if matches else (0, 0))
        # Each component is affine along y. Use y=0 and y=1 as the witness.
        table[missing] = tuple(x ^ mul[x ^ y][missing] for x, y in zip(table[0], table[1]))
        predictions[index] = table

    total = forced = unforced = extensions = false_converse = 0
    for m in product(field, repeat=4):
        total += 1
        idx = tuple(vertical(m, x) for x in (0, 1))
        if idx not in predictions:
            continue
        passed = {y for y in field if horizontal(m, y) in lists[y]}
        extensions += int(len(passed) == p - 1)
        for y in field:
            a = horizontal(m, y)
            b = predictions[idx][y]
            witness = ({0, 1} if y == missing else {y})
            if witness <= passed:
                for x in field:
                    check(evaluate(a, x) == evaluate(b, x), "prediction on its witness")
                    forced += 1
                if len(passed) < p - 1:
                    false_converse += 1
            elif a != b:
                unforced += 1
    check(unforced > 0 and false_converse > 0, "missing local/global distinction")
    check(extensions == len(genuine), "global list extensions")
    return dict(messages=total, seed_tuples=len(predictions), default_lines=fallbacks,
                verified_positions=forced, unsupported_failures=unforced,
                locally_forced_only=false_converse, global_extensions=extensions)


def sieve():
    """Distance and row counts for every triple of affine words on F_16."""
    p = 16
    field = range(p)
    mul = multiplication(p, 0x13)
    tables = [tuple(b ^ mul[a][x] for x in field) for a, b in product(field, repeat=2)]
    rows = [sum(1 << (p*i + c) for i, c in enumerate(w)) for w in tables]
    check(len(set(rows)) == 256, "affine parametrization")
    counts = [0] * 49
    extremal = None
    for i, j, k in combinations(range(len(rows)), 3):
        num = (rows[i] | rows[j] | rows[k]).bit_count()
        counts[num] += 1
        if num == 45 and extremal is None:
            extremal = (i, j, k)
    check(sum(counts) == 2763520 and not any(counts[:45]) and extremal, "all triples")
    # Here b=3 and eta=1/16. Three distinct missing rows in the same
    # slot eliminate a triple at precisely eta*P different slots.
    union = rows[extremal[0]] | rows[extremal[1]] | rows[extremal[2]]
    where = next(i for i in field if ((union >> (p*i)) & 65535).bit_count() == 3)
    mask = union & ~(65535 << (p*where))
    bad = [i for i in field if ((union & ~mask) >> (p*i)) & 65535]
    check(mask.bit_count() == 42 and bad == [where], "tight lost-slot bound")
    # Check greedy elimination on a different 42-row mask retaining two
    # parallel words. All survivors are pairwise far in this pool.
    permit = [set(range(2 + int(x < 10))) for x in field]
    pool = list(range(p*p))
    # eta=1/16, so a single failure is enough here. Count only the
    # individually bad indices when choosing the next slot.
    misses = [sum(w[x] not in permit[x] for x in field) for w in tables]
    bad = [j for j in pool if 16*misses[j] >= p]
    history, penalties = [len(pool)], [len(bad)]
    selected = []
    while bad:
        slot = min(field, key=lambda x: sum(tables[j][x] in permit[x] for j in bad))
        keep = [j for j in pool if tables[j][slot] in permit[slot]]
        left = [j for j in bad if tables[j][slot] in permit[slot]]
        check(p*len(left) <= (p-1)*len(bad), "individual penalty decrease")
        selected.append(slot)
        pool, bad = keep, left
        history.append(len(pool))
        penalties.append(len(bad))
    check(pool == [0, 1], "the two expected surviving words")
    # Duplicate good indices defeat a greedy count over the entire pool.
    too_many = [0]*10000 + [1, 2]
    removed = [i for i in too_many if tables[i][15] not in permit[15]]
    check(p*len(removed) < len(too_many), "multiplicity stress")
    check([i for i in too_many if 16*misses[i] >= p] == removed,
          "all bad indices removed despite many decoys")
    return dict(penalties=penalties, triples=sum(counts), histogram=counts[45:], attaining=list(extremal),
                isolated_slot=where, greedy=history, slots=selected,
                decoy_population=len(too_many), decoys_killed=len(removed))


def agreement():
    """A corrupted family for which just one selected line cannot work."""
    p = 64
    mul = multiplication(p, 0x43)
    field = range(p)
    # Parameter order 0,1,... on each direction through (0,0).
    lines = [tuple(p*x + mul[s][x] for x in field) for s in field]
    lines.append(tuple(range(p)))
    check(len({v for line in lines for v in line[1:]}) == p*p - 1, "pencil partition")
    center = bytes([42]) * (p*p)
    pool = [center]
    for line in lines:
        y = bytearray(center)
        for j in line:
            y[j] = 43
        pool.append(bytes(y))
    # Add tables outside the code which still agree at the data point.
    for t in range(1, 33):
        y = bytearray(center)
        for j in lines[t][1:31]:
            y[j] = 41
        pool.append(bytes(y))
    check(all(32*sum(a != b for a, b in zip(center, x)) < p*p for x in pool), "open ball")
    # The restricted degree here is <2, a smaller test than in the paper.
    def valid(x, line):
        a, b = x[line[0]], x[line[0]] ^ x[line[1]]
        return all(x[j] == (a ^ mul[b][t]) for t, j in enumerate(line))

    ok = [{j for j, x in enumerate(pool) if valid(x, line)} for line in lines]
    check(all({pool[j][0] for j in js} == {42, 43} for js in ok), "one-line mutation")
    pairs = [(i, j) for i, j in combinations(range(len(pool)), 2)
             if pool[i][0] != pool[j][0]]
    for i, j in pairs:
        check(2*sum(i in js and j in js for js in ok) <= len(lines), "pair density")
    remain = pairs
    chosen = []
    trajectory = [len(pairs)]
    while remain:
        i = min(range(len(lines)), key=lambda t: sum(
            a in ok[t] and b in ok[t] for a, b in remain))
        chosen.append(i)
        remain = [(a, b) for a, b in remain if a in ok[i] and b in ok[i]]
        trajectory.append(len(remain))
    passing = set.intersection(*(ok[i] for i in chosen))
    globally = set.intersection(*ok)
    check(len(chosen) == 2 and {pool[i][0] for i in passing} == {42}, "forced value")
    check(0 in globally and passing - globally, "invalid words can pass locally")
    return dict(words=len(pool), lines=len(lines), pair_counts=trajectory,
                selected=chosen, locally_valid=len(passing), invalid_survivors=len(passing-globally),
                selected_value=42)


def run():
    return dict(seed=seed(), sieve=sieve(), agreement=agreement())


if __name__ == "__main__":
    print(run())
