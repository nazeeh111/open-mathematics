"""Checks using scalar lists of ranks and literal enumeration of endings."""
from itertools import permutations, product
from three_layers import Compact, check_rejection, solve, summarize


def pairings(sites):
    """Enumerate by the last site, in contrast to the first-site census."""
    if not sites:
        yield ()
        return
    end = sites[-1]
    for row in pairings(sites[:-1]):
        yield row
    for other in sites[:-1]:
        rest = tuple(x for x in sites if x != end and x != other)
        for row in pairings(rest):
            yield row + ((other, end),)


def apply(row, data):
    y = list(data)
    for i, j in row:
        if y[i] > y[j]:
            y[i], y[j] = y[j], y[i]
    return tuple(y)


def site_mates(n, row):
    m = list(range(n))
    for i, j in row:
        m[i], m[j] = j, i
    return m


def identity(n, layer):
    return [min(i, j) for i, j in enumerate(site_mates(n, layer))]


def incidence(first, second, block, w, after):
    """Independent formulation of the two rank tests.

    A feeder is indexed by its lesser site. Test every pair block,
    even outside cycles. Ranks here are numbered from zero.
    """
    n = len(w)
    reach = [(min(block[i], block[j]), max(block[i], block[j]))
             for i, j in enumerate(second)]
    for i in range(n):
        if block[after[i]] not in reach[i]:
            return False
    for u in range(n-1):
        if block[u] != block[u+1]:
            continue
        p, q = w.index(u), w.index(u+1)
        if first[p] == q:
            # Both marked ranks leave together.
            if sorted((min(p, second[p]), min(q, second[q]))) != sorted(
                    (min(u, second[u]), min(u+1, second[u+1]))):
                return False
            continue

        def possible(site, dest):
            target = min(dest, second[dest])
            j = first[site]
            if j == site:
                return min(site, second[site]) == target
            low, high = sorted((j, site))
            return ((min(low, second[low]) == target and reach[high][1] > block[u])
                    or (min(high, second[high]) == target and reach[low][0] < block[u]))

        if not ((possible(p, u) and possible(q, u+1))
                or (possible(q, u) and possible(p, u+1))):
            return False
    return True


def ranks(n):
    sites = tuple(range(n))
    all_rows = tuple(pairings(sites))
    finals = [row for row in all_rows if all(i+1 == j for i, j in row)]
    cases = good = 0
    for a in all_rows:
        first = site_mates(n, a)
        for w in permutations(sites):
            x = apply(a, w)
            for b in all_rows:
                second = site_mates(n, b)
                y = apply(b, x)
                for f in finals:
                    expected = apply(f, y) == sites
                    assert incidence(first, second, identity(n, f), w, x) == expected
                    cases += 1
                    good += expected
    return cases, good


def masks(inputs):
    return [sum(1 << i for i, x in enumerate(bits) if x == 0) for bits in inputs]


def exhaustive(n):
    """Every attainable binary image, without a depth restriction, through n=4."""
    sites = tuple(range(n))
    rows = tuple(pairings(sites))
    finals = [r for r in rows if all(j == i+1 for i, j in r)]
    cube = frozenset(product((0, 1), repeat=n))
    todo = [cube]
    known = {cube}
    # Precompute the domain that each B,F pair sorts.
    accepts = {(b, f): {x for x in cube if apply(f, apply(b, x)) == tuple(sorted(x))}
               for b in rows for f in rows}
    feasible = total = trials = 0
    refutations = []
    for x in todo:
        s = summarize(n, masks(x))
        formula = Compact(s)
        existence = False
        for a in rows:
            after = frozenset(apply(a, word) for word in x)
            if after not in known:
                todo.append(after)
                known.add(after)
            for f in rows:
                middle = [b for b in rows if after <= accepts[b, f]]
                total += len(rows)
                existence |= bool(middle)
                if f not in finals:
                    continue
                chosen = {formula.A[i, j] for i, j in a} | {formula.F[j] for _, j in f}
                answer = [i if i in chosen else -i for i in range(1, len(formula.names))]
                prediction = False
                if all(set(answer).intersection(clause) for clause in formula.rows):
                    layers, no = formula.expand(answer)
                    prediction = not no
                    if prediction:
                        b = tuple(sorted(layers[1]))
                        assert any(tuple(sorted(g)) == b for g in middle)
                assert prediction == bool(middle)
                trials += 1
        result, proof = solve(s)
        assert existence == (result is not None)
        if result is None:
            check_rejection(s, proof)
            refutations.append((s, proof))
        else:
            feasible += 1
            assert all(apply(result[2], apply(result[1], apply(result[0], w))) == tuple(sorted(w))
                       for w in x)
    return len(known), total, trials, feasible, len(refutations)


if __name__ == "__main__":
    for i in range(1, 6):
        print("Ranks", i, ranks(i), flush=True)
        if 2 <= i <= 4:
            print("Binary images", i, exhaustive(i), flush=True)
