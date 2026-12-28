"""Verify the two reference certificates without either synthesis program.

The search on the final matching uses a subset recurrence. A return value
has bit 1 for an ending correct on the whole family and bit 2 for one that
passes the selected tests but fails another word.
"""
import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def digits(x):
    check(type(x) is int and 0 <= x < 1 << 18, "invalid word")
    return tuple(int(a) for a in f"{x:018b}"[::-1])


def schedule(data):
    for layer in data:
        used = set()
        for i, j in layer:
            check(type(i) is type(j) is int and 1 <= i < j <= 18, "bad pair")
            check(not used.intersection((i, j)), "repeated endpoint")
            used.update((i, j))
    return [[(i-1, j-1) for i, j in layer] for layer in data]


def apply(x, layers):
    a = list(x)
    for layer in layers:
        for i, j in layer:
            a[i], a[j] = sorted((a[i], a[j]))
    return tuple(a)


def image(layers):
    # A perfect first matching has exactly these 3^9 outputs.
    check(len(layers[0]) == 9, "unexpected first matching")
    for choices in itertools.product((0, 1, 2), repeat=9):
        bits = [0]*18
        for (i, j), ones in zip(layers[0], choices):
            bits[i], bits[j] = int(ones == 2), int(ones >= 1)
        yield apply(bits, layers[1:])


def mates(m):
    """All involutions with fixed points, by inserting the greatest wire."""
    if not m:
        yield ()
        return
    j = m - 1
    for v in mates(j):
        yield v + (j,)
        for i in range(j):
            if v[i] == i:
                yield v[:i] + (j,) + v[i+1:] + (i,)


def last_layer(v, target, sample):
    # Use the actual AND/OR results of every possible comparison.
    n = len(v)
    choices = [[] for _ in v]
    for i in range(n):
        if not ((v[i] ^ target[i]) & sample):
            choices[i].append((0, v[i] != target[i]))
        for j in range(i+1, n):
            err = ((v[i] & v[j]) ^ target[i]) | ((v[i] | v[j]) ^ target[j])
            if not err & sample:
                choices[i].append((1 << j, bool(err)))
                choices[j].append((1 << i, bool(err)))
    if any(not c for c in choices):
        return 0
    known = {0: 1}

    def options(remaining):
        if remaining not in known:
            i = (remaining & -remaining).bit_length() - 1
            rest = remaining ^ (1 << i)
            status = 0
            for bit, error in choices[i]:
                if bit and not rest & bit:
                    continue
                smaller = options(rest ^ bit)
                if smaller:
                    status |= 2 if error else smaller
            known[remaining] = status
        return known[remaining]

    return options((1 << n) - 1)


def universal(words, tests, feasible):
    # The infeasible case needs only the chosen tests. Trim common
    # constant ends, which stay unchanged under all ascending layers.
    data = sorted(words if feasible else tests)
    left = min(x.index(1) for x in data)
    right = 18 - min(x[::-1].index(0) for x in data)
    sample = sum(1 << i for i, x in enumerate(data) if x in tests)

    def transpose(xs):
        return [sum(x[j] << i for i, x in enumerate(xs)) for j in range(left, right)]

    columns = transpose(data)
    target = transpose([sorted(x) for x in data])
    frequency = [0, 0, 0, 0]
    for row in mates(len(columns)):
        v = [columns[i] & columns[j] if i < j else columns[i] | columns[j]
             for i, j in enumerate(row)]
        frequency[last_layer(v, target, sample)] += 1
    check(frequency[2:] == [0, 0] and bool(frequency[1]) == feasible,
          "an ending contradicts the sample")
    return left+1, right, frequency


def classification(words, failures):
    """All test sets at the ninth cut, including reversal symmetry."""
    data = sorted(words)
    a = min(x.index(1) for x in data)
    b = 18 - min(x[::-1].index(0) for x in data)
    check((a, b, len(data)) == (3, 15, 16), "unexpected active interval")
    dual = [data.index(tuple(1-y for y in reversed(x))) for x in data]

    def mask(subset):
        return sum(1 << data.index(x) for x in subset)

    edges = [mask(f) for f in failures]
    check(len(edges) == 52 and all(
        t == u or t & u != t for t in edges for u in edges
    ) and len(set(edges)) == len(edges), "failure supports")
    check([sum(s.bit_count() == k for s in edges) for k in range(2, 6)]
          == [13, 4, 25, 10], "support sizes")
    candidates = {t for t in range(1 << 16) if all(t & e for e in edges)}
    minima = [t for t in sorted(candidates)
              if all(t ^ (1 << i) not in candidates for i in range(16) if t >> i & 1)]
    check(len(candidates) == 1982 and len(minima) == 402, "hitting sets")

    # Bit j denotes the j-th inclusion-minimal candidate test set.
    full = (1 << len(minima)) - 1
    keep = [sum(1 << j for j, t in enumerate(minima) if not t >> i & 1)
            for i in range(16)]
    cache = [full]
    for t in range(1, 1 << 16):
        cache.append(cache[t & (t-1)] & keep[(t & -t).bit_length()-1])

    def transpose(xs):
        return [sum(x[j] << i for i, x in enumerate(xs)) for j in range(a, b)]

    initial = transpose(data)
    target = transpose([sorted(x) for x in data])
    n = b - a

    def check_second(v):
        # Compute the pair of sets (can pass, can pass with an error).
        # A choice must be legal for the same test set on every wire.
        alive = full
        choices = [[] for _ in v]
        for i in range(n):
            possible = 0
            for j in range(n):
                if i <= j:
                    err = ((v[i] & v[j]) ^ target[i]) | ((v[i] | v[j]) ^ target[j])
                else:
                    err = ((v[j] & v[i]) ^ target[j]) | ((v[j] | v[i]) ^ target[i])
                ok = cache[err]
                possible |= ok
                if ok and j >= i:
                    choices[i].append((0 if i == j else 1 << j, ok, bool(err)))
            alive &= possible
            if not alive:
                return 0, 0
        memo = {0: (alive, 0)}

        def reduce(remaining):
            if remaining not in memo:
                i = (remaining & -remaining).bit_length()-1
                rest = remaining ^ (1 << i)
                accepted = incorrect = 0
                for bit, ok, wrong in choices[i]:
                    if bit and not rest & bit:
                        continue
                    can, bad = reduce(rest ^ bit)
                    accepted |= ok & can
                    incorrect |= ok & (can if wrong else bad)
                memo[remaining] = accepted, incorrect
            return memo[remaining]

        return reduce((1 << n) - 1)

    seen = count = 0
    for row in mates(n):
        v = [initial[i] & initial[j] if i < j else initial[i] | initial[j]
             for i, j in enumerate(row)]
        accepts, errors = check_second(v)
        check(not errors, "a candidate misses an incorrect ending")
        seen |= accepts
        count += 1
    check(seen == full and count == 140152, "incomplete matching coverage")
    counts = []
    for k in range(10, 17):
        selected = [x for x in candidates if x.bit_count() == k]
        symmetric = sum(all(t >> dual[i] & 1 for i in range(16) if t >> i & 1)
                        for t in selected)
        counts.append([len(selected), sum(t in minima for t in selected), symmetric])
    check(counts == [[88, 88, 0], [646, 314, 22], [742, 0, 12], [382, 0, 14],
                     [107, 0, 7], [16, 0, 2], [1, 0, 1]], "test counts")
    print("All tests, inclusion-minimal tests and symmetric tests, sizes 10 to 16",
          counts, flush=True)
    return data, minima


def certificate(path, d, item):
    lines = path.read_text().splitlines()
    rows = schedule([[list(map(int, word.split(","))) for word in line.split()]
                     for line in lines])
    check(len(rows) == 11 and sum(map(len, rows)) == 78, "unexpected reference")
    cut = set(image(rows[:d]))
    check(len(cut) == {8: 56, 9: 35}[d], "wrong cut size")
    words = {x for x in cut if x != tuple(sorted(x))}
    tests = set(map(digits, item["cut"]))
    check(len(tests) == len(item["cut"]) == len(item["tests"]) == {8: 3, 9: 10}[d],
          "wrong number of tests")
    check(tests <= words, "test outside the image")
    for original, x in zip(item["tests"], item["cut"]):
        check(apply(digits(original), rows[:d]) == digits(x), "incorrect preimage")
    if d == 8:
        check(item["solution"] is None, "unexpected solution")
        check(item["tests"] == [99458, 217281, 205216], "different opening example")
        check(item["cut"] == [223232, 255488, 256000], "different cut example")
    else:
        two = schedule(item["solution"])
        check(len(two) == 2 and all(apply(x, two) == tuple(sorted(x)) for x in cut),
              "incorrect solution")
    lo, hi, counts = universal(words, tests, d == 9)
    failures = []
    for ending in item["errors"]:
        pair = schedule(ending)
        check(len(pair) == 2, "wrong ending depth")
        failed = {x for x in words if apply(x, pair) != tuple(sorted(x))}
        check(failed and tests & failed, "invalid counterexample")
        failures.append(failed)
    if d == 9:
        classification(words, failures)
    count = 0
    for smaller in itertools.combinations(sorted(words), len(tests)-1):
        check(any(f.isdisjoint(smaller) for f in failures), "uncovered smaller sample")
        count += 1
    print(f"Layer {d}. Wires {lo} to {hi}. First matchings {sum(counts)}."
          f" Counts {counts}. Smaller samples {count}.", flush=True)


def main():
    data = json.loads((HERE / "reference.json").read_text())
    check(set(data) == {"8", "9"}, "missing case")
    for d in (8, 9):
        certificate(HERE.parent / "networks" / "18.txt", d, data[str(d)])


if __name__ == "__main__":
    main()
