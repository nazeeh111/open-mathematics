"""Reproduce the test-size examples and the two reference calculations offline."""
from itertools import combinations, product
from pathlib import Path
from minimum import Family, bits, image, read_layers, export
import negative
import positive
import reference as independent
from unrestricted import solve, legal, simulate, goal, require

HERE = Path(__file__).resolve().parent


def direct(n, words, schedule):
    legal(n, schedule)
    return {x for x in words if simulate(x, schedule) != goal(n, x)}


def small_check():
    # Enumerate the entire space of endings independently of the
    # search on records. Sorted words can be omitted from each sample.
    for n in (3, 4):
        X = Family(n, range(1 << n))
        outcomes = []
        for e in product(negative.matchings(range(n)), repeat=2):
            error = direct(n, X.xs, e)
            mask = sum(1 << j for j, x in enumerate(X.xs) if x in error)
            require(mask == X.failures(e), "scalar and column disagreement")
            outcomes.append(mask)
        for subset in range(1 << len(X.xs)):
            found = X.alternative(subset)
            possible = any(m and not m & subset for m in outcomes)
            require((found is not None) == possible, "disagreement on an alternative")
        # For each family compare the minimum with all possible test sets.
        for subset in range(1 << len(X.xs)):
            words = X.selected(subset)
            answer = solve(n, words)
            allowed = [m for m in outcomes if not m & subset]
            require(bool(allowed) == (answer is not None), "completion disagreement")
            if allowed:
                objective = [subset & m for m in outcomes if subset & m]
                expected = next(k for k in range(len(words)+1)
                                if any(all(any(m >> j & 1 for j in ids)
                                           for m in objective)
                                       for ids in combinations(bits(subset), k)))
                m, z = Family(n, words).minimum([])
                require(z is not None and m.bit_count() == expected, "minimum mismatch")
        print("Direct controls at width", n, 1 << len(X.xs), "families", flush=True)


def test(n, words, expected, possible):
    X = Family(n, words)
    witnesses = []
    chosen, end = X.minimum(witnesses)
    require((end is not None) == possible and chosen.bit_count() == expected, "minimum")
    if end is not None:
        require(not direct(n, X.xs, end), "failed completion")
    else:
        require(solve(n, X.selected(chosen)) is None, "invalid obstruction")
    require(X.alternative(chosen) is None, "a bad ending passed the tests")
    errors = [direct(n, X.xs, z) for z in witnesses]
    require(all(errors) and all(set(X.selected(chosen)) & err for err in errors),
            "invalid witness list")
    # Independent lower check by covering witness indices with test words.
    supports = sorted({sum(1 << k for k, err in enumerate(errors) if x in err)
                       for x in X.xs}, reverse=True)
    indices = [(1 << k) for k in range(len(errors))]
    containing = {t: [mask for mask in supports if mask & t] for t in indices}

    def fits(left, slots):
        if not left:
            return True
        if not slots:
            return False
        t = min((b for b in indices if left & b), key=lambda x: len(containing[x]))
        return any(fits(left & ~opt, slots - 1) for opt in containing[t])

    require(not fits((1 << len(errors)) - 1, expected-1), "smaller cover exists")
    return X.selected(chosen), end, len(witnesses)


def reference():
    path = HERE.parent / "networks" / "18.txt"
    rows = read_layers(18, path)
    require(len(rows) == 11 and sum(map(len, rows)) == 78, "wrong reference")
    raw = image(18, rows)
    require(len(raw) == 19 and all(x == goal(18, x) for x in raw), "bad reference")
    for d, cut, minimum in [(8, 56, 3), (9, 35, 10)]:
        data = image(18, rows[:d])
        require(len(data) == cut, "reference cut size")
        selected, end, count = test(18, data, minimum, d == 9)
        original = [data[x] for x in selected]
        require([simulate(x, rows[:d]) for x in original] == selected, "preimages")
        print("Reference", d, "cut", len(data), "minimum", minimum, flush=True)
        print("Inputs", *original, "\nCut tests", *selected, flush=True)
        print("Counterexamples", count, "ending", export(end) if end else None, flush=True)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions for the finite checks.")
    small_check()
    positive.small()
    positive.local()
    for n in range(6, 19):
        positive.full(n)
        _, _, _, words, size = positive.construction(n)
        test(n, words, size, True)
        if n >= 8:
            negative.example(n)
            test(n, negative.defects(n).values(), n-1, False)
    reference()
    independent.main()
    print("All positive, negative and reference examples passed.")


if __name__ == "__main__":
    main()
