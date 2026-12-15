"""Exact finite checks for disjoint-xor.tex, using only the standard library.

Run with no arguments to reconstruct and verify the committed results.
Run with --write to generate a new record after reviewing its differences.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def blocks(n):
    """All unordered partitions, each block given as a tuple of positions."""
    if not n:
        yield ()
        return
    for partition in blocks(n - 1):
        yield (*partition, (n - 1,))
        for index, block in enumerate(partition):
            yield (*partition[:index], (*block, n - 1), *partition[index + 1:])


@cache
def fibers(n, block):
    masks = [0] * (1 << len(block))
    for x in range(1 << n):
        index = sum(((x >> j) & 1) << t for t, j in enumerate(block))
        masks[index] |= 1 << x
    return tuple(masks)


@cache
def factors(n, block):
    # Fix the value at zero. A global sign can be put on the largest factor.
    masks = [0]
    for fiber in fibers(n, block)[1:]:
        masks += [x | fiber for x in masks]
    return tuple(masks)


def products(n, partition):
    if not partition:
        yield 0
        return
    for x in products(n, partition[1:]):
        for y in factors(n, partition[0]):
            yield x ^ y


def profiles(n, truth):
    """Return optimal error counts for every width, on 2**n points."""
    size = 1 << n
    best = [[size] * (n + 1) for _ in range(3)]
    # For one and two factors enumerate supports separately. When the
    # largest block ties an unused singleton, either of them might be used.
    families = [set(), set(), set()]
    for partition in blocks(n):
        # In the unrestricted case, assigning unused bits to additional
        # singleton constant factors always gives a partition.
        families[2].add(partition)
        for block in partition:
            families[0].add((block,))
        families[1].update(combinations(partition, 2))
    families[1].update(families[0])
    for row, candidates in zip(best, families):
        for partition in candidates:
            ordered = sorted(partition, key=len, reverse=True)
            largest, others = ordered[0], tuple(ordered[1:])
            masks = fibers(n, largest)
            width = len(largest)
            count = 1 << (n - width)
            # Optimize the largest truth table independently on its fibers.
            for rest in products(n, others):
                residual = truth ^ rest
                loss = sum(min(c, count - c) for c in
                           ((residual & mask).bit_count() for mask in masks))
                row[width] = min(row[width], loss)
    for row in best:
        for b in range(1, n + 1):
            row[b] = min(row[b], row[b - 1])
    return tuple(tuple(row[1:]) for row in best)


def brute_profiles(n):
    """Independent full enumeration, including the largest factor."""
    rows = [[set() for b in range(n)] for _ in range(3)]
    for partition in blocks(n):
        for count in range(1, len(partition) + 1):
            for part in combinations(partition, count):
                width = max(map(len, part))
                for guesses in product(*(range(1 << (1 << len(s))) for s in part)):
                    mask = 0
                    for x in range(1 << n):
                        parity = 0
                        for support, bits in zip(part, guesses):
                            i = sum(((x >> j) & 1) << t for t, j in enumerate(support))
                            parity ^= (bits >> i) & 1
                        mask |= parity << x
                    for cap, row in zip((1, 2, n), rows):
                        if count <= cap:
                            for b in range(width - 1, n):
                                row[b].add(mask)
    for truth in range(1 << (1 << n)):
        brute = tuple(tuple(min((t ^ truth).bit_count() for t in cell)
                            for cell in row) for row in rows)
        require(profiles(n, truth) == brute, ("brute profile", n, truth))


def small_profiles():
    for n in (1, 2, 3):
        brute_profiles(n)
    data = []
    # N = 8, k = 2, d = 4, t = 1. Six used bits before pruning.
    for keep in (4, 2):
        n = 2 + keep
        truth = 0
        for x in range(1 << n):
            i = x % 4
            bit = (x >> (2 + i)) & 1 if i < keep else int(i == 3)
            truth |= bit << x
        require(truth.bit_count() == 1 << (n - 1), "unbalanced")
        a, b, c = profiles(n, truth)
        require(all(i >= j >= k for i, j, k in zip(a, b, c)), "classes")
        data.append(dict(variables=n, leaves=4 + keep, denominator=1 << n,
                         junta=a, two=b, unrestricted=c))
    return data


@cache
def shapes(s):
    if s == 1:
        return (None,)
    return tuple((l, r) for a in range(1, s) for l in shapes(a)
                 for r in shapes(s - a))


@cache
def leaf_count(tree):
    return 1 if tree is None else sum(map(leaf_count, tree))


def dfs():
    tests = count = 0
    for s in range(1, 11):
        for tree in shapes(s):
            count += 1
            pending = [(tree, Q(1))]
            b = leaves = 0
            mass = Q(0)
            while pending:
                t, weight = pending.pop()
                if t is None:
                    mass += weight
                    leaves += 1
                    require(mass >= Q(leaves, s), "mass")
                    continue
                require(leaves >= b - (s.bit_length() - 1), "unfinished")
                require(len(pending) <= s.bit_length() - 1, "stack")
                tests += 1
                b += 1
                u, v = sorted(t, key=leaf_count)
                pending.extend([(v, weight / 2), (u, weight / 2)])
            require(b + 1 == leaves == s and mass == 1, "traversal")
    return dict(shapes=count, budgets=tests)


def reduced_trees(s, available):
    if s == 1:
        yield -1
        yield 1
        return
    for j in available:
        free = tuple(x for x in available if x != j)
        for a in range(1, s):
            for l in reduced_trees(a, free):
                for r in reduced_trees(s - a, free):
                    if isinstance(l, int) and l == r:
                        continue
                    yield (j, l, r)


def evaluate(tree, x):
    while isinstance(tree, tuple):
        tree = tree[1 + ((x >> tree[0]) & 1)]
    return tree


def rounding():
    total = cases = 0
    for s in (3, 4):
        for tree in reduced_trees(s, (0, 1, 2)):
            total += 1
            left, right = tree[1:]
            if s == 3 or isinstance(left, int) or isinstance(right, int):
                cost = 0
                a = Q(abs(sum(evaluate(tree, x) for x in range(8))), 8)
            elif left[0] == right[0]:
                cost, a = 2, Q(1)
            else:
                cost = 1
                a = Q(sum(evaluate(tree, x) * evaluate(left, x)
                          for x in range(8)), 8)
            # Both sides are affine in x. Checking endpoints covers the interval.
            for x in (2, 4):
                require((s - 1 - cost) - x * (1 - a) >= Q((4 - x) * (s - 2), 4),
                        ("small subtree", tree, x))
                cases += 1
    for n in range(2, 8193):
        d = 1 << (n.bit_length() - 2)
        x = Q(n, d)
        delta = Q(min(n - 2*d, 4*d - n), n)
        require((4 - x) * (x - 2) >= x * delta, ("rounding", n))
        N = min((2*d, 4*d), key=lambda v: abs(n - v))
        if n < N:
            j = 2 * ((N - n + 1) // 2)
            require(j <= N // 2 and N - j <= n and j % 2 == 0, "pruning")
    return dict(reduced_trees=total, endpoints=cases, dimensions=8191)


def laws():
    """Exhaust the conditional-mean laws by recursion, up to t = 8."""
    # Entries are (revealed count, law of t*Z). Count multiplicities.
    table = {(0, ((0, 1),)): 1, (1, ((-1, 1), (1, 1))): 1}
    info = []
    for t in (1, 2, 4, 8):
        if t > 1:
            next_table = Counter()
            for (a, l), ml in table.items():
                for (b, r), mr in table.items():
                    hidden, seen = Counter(), Counter()
                    for i, mi in l:
                        for j, mj in r:
                            hidden[i + j] += mi * mj
                            seen[2*i] += mi * mj
                            seen[2*j] += mi * mj
                    next_table[a + b, tuple(sorted(hidden.items()))] += ml * mr
                    next_table[a + b + 1, tuple(sorted(seen.items()))] += ml * mr
            table = next_table
        require(sum(table.values()) == 1 << (2*t - 1), "law coverage")
        for s, law in table:
            p = dict(law)
            require(sum(p.values()) == 1 << s, "law mass")
            require(all(p[-i] == v and abs(i) <= t for i, v in law), "symmetry")
            require(2 * sum(abs(i) * v for i, v in law)
                    <= (s+1) * (1 << s) - p.get(0, 0), "selector inequality")
        if t <= 4:
            n = 2*t - 1
            brute = Counter()
            for mask in range(1 << n):
                partial = Counter()
                for x in range(1 << n):
                    i = 0
                    while i < t - 1:
                        i = 2*i + 1 + ((x >> i) & 1)
                    partial[x & mask] += 1 - 2 * ((x >> i) & 1)
                s = mask.bit_count()
                law = Counter(Q(a*t, 1 << (n - s)) for a in partial.values())
                brute[s, tuple(sorted(law.items()))] += 1
            require(brute == table, "independent exhaustive law comparison")
        info.append(dict(terminals=t, laws=len(table), subsets=sum(table.values())))
    return info


def assign_prefixes(h, kind):
    """Return distinct path literals of complete but adaptive prefixes."""
    paths = []
    rng = Random(10007 + h)
    pool = tuple(range(2*h+2))

    def visit(path, heap=0):
        if len(path) == 2*h:
            paths.append(dict(path))
            return
        if kind == "shared":
            j = len(path)
        elif kind == "private":
            j = heap
        else:
            j = rng.choice([x for x in pool if x not in path])
        for bit in (0, 1):
            visit({**path, j: bit}, 2*heap + 1 + bit)
    visit({})
    return paths


def split(paths, h):
    need = 1 << (2*h - 3)
    side = set()
    for j in sorted(set().union(*paths)):
        side.add(j)
        ranked = sorted(range(len(paths)),
                        key=lambda i: len(side & paths[i].keys()), reverse=True)
        score = lambda i: len(side & paths[i].keys())
        if score(ranked[need - 1]) >= h:
            require(score(ranked[need]) <= h, "jumped over a tie")
            return side, ranked[:need], ranked[need:2*need]
    raise ArithmeticError("no split")


def prefix_checks():
    info = []
    for h in range(2, 6):
        for kind in ("shared", "private", "adaptive"):
            paths = assign_prefixes(h, kind)
            side, first, second = split(paths, h)
            maxima = []
            for j, indices in enumerate((first, second)):
                terms = [{a: b for a, b in paths[i].items()
                          if (a in side) == (j == 0)} for i in indices]
                require(all(len(test) >= h for test in terms), "literals")
                # Exact maximum overlap via branching only on conflicting bits.
                def maximum(candidates):
                    zero = {a for test in candidates for a, b in test.items() if not b}
                    one = {a for test in candidates for a, b in test.items() if b}
                    if not zero & one:
                        return len(candidates)
                    a = min(zero & one)
                    return max(maximum([test for test in candidates
                                        if test.get(a, v) == v]) for v in (0, 1))

                high = maximum(terms)
                require(high <= 1 << h, "load")
                maxima.append(high)
            require(not set(first) & set(second), "overlapping lists")
            info.append(dict(h=h, kind=kind, path_count=len(paths), loads=maxima))
    return info


def isolate():
    checks = []
    for h in range(6, 19):
        q = 1 << h
        d, k, r = q*q, 2*h, max(1, q//256)
        m = d // 8
        # Conditional on selecting i, at most q-1 other passing tests
        # on the same side and q on the other. Compute exact survival.
        same = Q(comb(m-q, r-1), comb(m-1, r-1))
        opposite = Q(comb(m-q, r), comb(m, r))
        require(same * opposite >= Q(7, 8), "isolation")
        require(1-Q(8, 11)-Q(1, 256)-Q(9, 8*q) > Q(1, 4), "retention")
        require(Q(4*9, 8*q) <= Q(9, 128), "mean bias")
        require(Q(11, 8)+Q(k, q) <= Q(25, 16), "prefix allowance")
        for n in (q**3, 8*q**3-1):
            b = int(r * (k + Q(11*n, 8*d)))
            require((Q(2*r, d)*same*opposite*Q(119, 128) - Q(b, n))/2
                    >= Q(1, 8192*q), "width charge")
        checks.append(dict(h=h, paths=d, selected=r,
                           survival_ppm=int(same * opposite * 10**6)))
    return checks


def centers():
    # Exact signed factors, including a biased private function.
    total = 0
    for count in (0, 1, 7, 15, 16, 17, 25, 31, 32):
        mu = Q(2*count-32, 32)
        mass = defaultdict(Q)
        for i in range(32):
            f = 1 if i < count else -1
            mean = Q(f-mu, 1+abs(mu))
            for z in (-1, 1):
                mass[f, z] += (1+z*mean)/64
        require(sum(mass.values()) == 1 and min(mass.values()) >= 0, "distribution")
        require(sum(z*w for (f, z), w in mass.items()) == 0, "centering")
        for active in product((False, True), repeat=2):
            for matches in (0, 1, 2):
                # If no matching selected subtree, use an independent target
                # biased arbitrarily (even constant).
                expectation = Q()
                for ((f, z), wf), ((g, y), wg) in product(mass.items(), repeat=2):
                    truth = (1, f, g)[matches]
                    for xi in (-1, 1):
                        pred = (z if active[0] else xi) * (xi*y if active[1] else 1)
                        expectation += wf * wg * pred * truth / 2
                correct = sum(active) == 1 and matches and active[matches-1]
                require(expectation == (1-abs(mu) if correct else 0), "wrong route")
                total += 1
    return total


def selector(start, t):
    if t == 1:
        return (start, 0, 1)
    return (start, selector(start+1, t//2), selector(start+t, t//2))


def address_tree(slots, j=0):
    if len(slots) == 1:
        return slots[0]
    half = len(slots) // 2
    return (j, address_tree(slots[:half], j+1), address_tree(slots[half:], j+1))


def freeze(tree, fixed):
    if isinstance(tree, int):
        return tree
    j, l, r = tree
    if j in fixed:
        return freeze((l, r)[fixed[j]], fixed)
    return (j, freeze(l, fixed), freeze(r, fixed))


def statistics(tree, seen=frozenset()):
    if isinstance(tree, int):
        return 1, Q(tree), set()
    j, l, r = tree
    require(j not in seen, "repeated on path")
    a, b, c = statistics(l, seen | {j})
    d, e, f = statistics(r, seen | {j})
    return a+d, (b+e)/2, c | f | {j}


def lift():
    # Try actual balanced comparators with a planted two-bit AND.
    q, k = 8, 6
    d, N = q**2, q**3
    slots = [selector(k+i*(q-1), q//2) for i in range(d)]
    f = (k, 0, (k+1, 0, 1))
    neg = (k, 1, (k+1, 1, 0))
    slots[0] = (k+2, f, neg)
    target = address_tree(slots)
    leaves, mean, used = statistics(target)
    require(leaves == N-q+6 and mean == Q(1, 2), "budget and balance")
    require(max(used) < N, "dimension")
    # An output wrong exactly when the first address, balancing bit,
    # first original bit and one dummy bit are all zero.
    modified = (k, (N-1, 1, 0), (k+1, 0, 1))
    slots[0] = (k+2, modified, neg)
    learner = address_tree(slots)
    fixed = {i: 0 for i in range(k)} | {k+2: 0}
    errors, probes, calls = [], 0, 0
    for dummy in (0, 1):
        decoded = freeze(learner, {**fixed, N-1: dummy})
        loss = 0
        for v in range(4):
            x = (v << k) | (dummy << (N-1))
            loss += (evaluate(decoded, x) != int(v == 3))
        errors.append(Q(loss, 4))
    err = sum(errors)/2
    require(err/(2*d) == Q(1, N) and err == Q(2, q), "conditional error")
    # Exercise off-path queries too. The next query depends on the last answer.
    rng = Random(1024)
    answer = 0
    for i in range(8192):
        x = rng.getrandbits(N) ^ (answer * (2**N-1))
        index = 0
        for j in range(k):
            index = 2*index + ((x >> j) & 1)
        if index == 0:
            answer = int(((x >> k) & 3) == 3) ^ ((x >> (k+2)) & 1)
            calls += 1
        else:
            a = k + index*(q-1)
            width = q//2
            while width > 1:
                a += width if x & (1 << a) else 1
                width //= 2
            answer = (x >> a) & 1
        require(answer == evaluate(target, x), "membership simulation")
        probes += 1
    require(0 < calls < probes, "oracle coverage")
    return dict(N=N, leaves=leaves, used=len(used), errors=[str(x) for x in errors],
                queries=probes, original_calls=calls, overall=str(err/(2*d)))


def report():
    return dict(profiles=small_profiles(), dfs=dfs(), rounding=rounding(),
                selector=laws(), prefix=prefix_checks(), isolation=isolate(),
                sign_cases=centers(), lift=lift())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    values = report()
    printed = json.dumps(values, sort_keys=True, indent=2) + "\n"
    record = HERE / "checks.json"
    if args.write:
        record.write_text(printed)
    require(record.read_text() == printed, "different record")
    print("verified", record.name)
    for key, value in values.items():
        print(key, value)
