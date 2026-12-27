"""Independent finite tests of the two interfaces, without a SAT solver."""
from collections import Counter, defaultdict
from itertools import permutations
from math import comb
from random import Random

from profiles import (anchor, block_form, histogram, label, matching, names,
                      obstruction, optimum, pairs, pattern, play, require)
from first import both_ends, boxes, submasks, dimension, images, joint, rows_of_weights


def matchings(vertices):
    if not vertices:
        yield ()
        return
    i, *other = vertices
    yield from matchings(other)
    for t, j in enumerate(other):
        for tail in matchings(other[:t]+other[t+1:]):
            yield ((i, j),)+tail


def first_choices(n):
    m = n//2
    for perm in permutations(range(n-m, n)):
        yield tuple(enumerate(perm))


def compare_openings(n, all_first):
    """Compare the obstruction with the full forward image, including idles."""
    choices = list(matchings(range(n)))
    profiles = {e: matching(n, e) for e in choices}
    forward = {e: [play(x, e) for x in range(1 << n)] for e in choices}
    present = absent = 0
    for a in choices if all_first else first_choices(n):
        first = set(forward[a])
        for b in choices:
            targets = {forward[b][x] for x in first}
            p, q = profiles[a], profiles[b]
            for x in range(1 << n):
                witness = obstruction(p, q, x)
                require((witness is None) == (x in targets), (n, a, b, x, witness))
            present += len(targets)
            absent += (1 << n)-len(targets)
    return present, absent


def direct(n, y, v, f):
    return play(play(y, v), f) == anchor(n, n-y.bit_count())


def columns(n):
    return [((1 << (1 << n))-1)//((1 << (1 << i))+1) << (1 << i) for i in range(n)]


def sorted_inputs(bits, *rows):
    wires = list(bits)
    for row in rows:
        for i, j in row:
            wires[i], wires[j] = wires[i] & wires[j], wires[i] | wires[j]
    wrong = 0
    for low, high in zip(wires, wires[1:]):
        wrong |= low & ~high
    return ((1 << (1 << len(bits)))-1) ^ wrong


def compare_endings(n):
    """List both rows independently, then test each accepted column by bitsets."""
    rows = list(matchings(range(n)))
    bits = columns(n)
    accepts = []
    for f in rows:
        if any(i+1 != j for i, j in f):
            continue
        separated = set(i+1 for i, j in f)
        for v in rows:
            if any(sum(k not in separated for k in range(i+1, j+1)) != 1 for i, j in v):
                continue
            require(block_form(n, v, f), "boundary rule")
            accepts.append(sorted_inputs(bits, v, f))
    target = {anchor(n, k) for k in range(n+1)}
    for key in names(n):
        y = pattern(n, *key)
        require(label(n, y) == key and y not in target, "pattern collision")
        target.add(y)
    union = 0
    for z in accepts:
        union |= z
    require(union == sum(1 << x for x in target), "support of all endings")
    for x in range(1 << n):
        require((label(n, x) is not None) == (x in target), "label test")
    # Random nonnegative scores have only five bit planes.
    rng = Random(4571+n)
    for _ in range(21):
        weights = [rng.randrange(32) for _ in range(1 << n)]
        planes = [sum(1 << x for x, a in enumerate(weights) if a >> t & 1) for t in range(5)]
        def count(z):
            return sum((z & mask).bit_count() << t for t, mask in enumerate(planes))
        best = max(map(count, accepts))
        cost, v, f = optimum(n, histogram(n, enumerate(weights)))
        require(best == sum(weights)-cost == count(sorted_inputs(bits, v, f)), "score mismatch")
    return len(accepts)


def independent(rows, prime=1009):
    """A nonzero minor modulo the prime gives the same lower bound over Q."""
    base = {}
    for row in rows:
        r = list(row)
        for i in range(len(r)):
            if not r[i]:
                continue
            if i not in base:
                inv = pow(r[i], -1, prime)
                base[i] = [a*inv % prime for a in r]
                break
            r = [(a-r[i]*b) % prime for a, b in zip(r, base[i])]
    return len(base)


def test_rank(m):
    """Direct matching indicators on every input, grouped by number of zeros."""
    n = 2*m
    table = list(first_choices(n))
    groups = defaultdict(list)
    for x in range(1 << n):
        groups[n-x.bit_count()].append([int(x == play(x, p)) for p in table])
    for k, rows in groups.items():
        require(independent(rows) == dimension(m, k), "opening dimension")
    require(independent(row for group in groups.values() for row in group) == comb(2*m, m)//(m+1),
            "all opening levels")
    return len(table)


def test_permutations(m):
    n = 2*m
    rng = Random(1873+n)
    samples = list(matchings(range(n)))
    for trial in range(2):
        middle = [rng.choice(samples) for _ in range(trial+2)]
        for raw in (False, True):
            data = dict(rows_of_weights(m, middle, raw))
            cubes = dict(boxes(m, middle, raw))
            best = 1 << n
            for pi in permutations(range(m)):
                opening = tuple((i, m+j) for i, j in enumerate(pi))
                weights = Counter()
                for a, b in enumerate(images(m, pi)):
                    weights.update(data[a, b])
                arrivals = [play(x, opening) for x in range(1 << n)]
                actual = Counter()
                for y in arrivals if raw else set(arrivals):
                    for layer in middle:
                        y = play(y, layer)
                    actual[label(n, y)] += 1
                require(actual == weights, "first and last histogram")
                combined = Counter()
                for d, r in enumerate(images(m, pi)):
                    combined.update(cubes[d, r])
                scale = 1 if raw else (1 << m)
                require(combined == Counter({u: v*scale for u, v in actual.items()}),
                        "free cubes and multiplicities")
                best = min(best, optimum(n, actual)[0])
            result = joint(m, middle, raw)
            require(result[0] == best, "joint optimum")


def audit():
    for mask in range(512):
        expected = [x for x in range(mask, -1, -1) if not x & ~mask]
        require(list(submasks(mask)) == expected, "subsets")
    for n in range(3, 8):
        print("opening", n, *compare_openings(n, n <= 6), flush=True)
    for n in range(3, 10):
        print("ending", n, compare_endings(n), flush=True)
    for m in range(2, 6):
        print("rank", m, test_rank(m), flush=True)
        if m <= 4:
            test_permutations(m)
    require(len(list(names(18))) == 191 and dimension(9, 9) == 4862
            and both_ends(9) == 399600, "eighteen-wire counts")


if __name__ == "__main__":
    audit()
