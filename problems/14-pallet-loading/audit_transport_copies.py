"""Direct checks of interval orbits and translation-copy compilation."""

from collections import Counter
from itertools import combinations, product
from math import gcd
from random import Random

from transport_copies import Copies, check, orbits
from transport_words import Rope


def direct(n, pairs):
    parent = list(range(n))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    for i, j, width in pairs:
        for k in range(width):
            parent[root(i + k)] = root(j + k)
    return len({root(i) for i in range(n)})


def orbit_checks(rng, stats):
    def test(n, pairs):
        answer = orbits(n, pairs, stats)
        check(answer == direct(n, pairs), (n, pairs))
        stats["orbit tables"] += 1

    # The 29-point fixed-coordinate example in the Math Referee analysis.
    witness = [(13, 14, 11), (0, 16, 13)]
    test(29, witness)
    check(orbits(29, witness) == 5)
    for n in range(1, 8):
        options = [
            (x, y, m) for x, y in combinations(range(n), 2) for m in range(1, n - y + 1)
        ]
        for p in (0, 1, 2, 3):
            for choices in combinations(options, p):
                test(n, choices)
    for _ in range(1600):
        n = rng.randint(2, 120)
        pairs = []
        for _ in range(rng.randint(1, 15)):
            m = rng.randint(1, n)
            pairs.append((rng.randint(0, n - m), rng.randint(0, n - m), m))
        test(n, pairs)
    for m in (2**64 + 13, 2**333 + 9, 2**4096 + 1):
        n = m * m * 4
        for a, b in ((m, 2 * m), (7 * m, 5 * m), (6 * m + 3, 10 * m - 1)):
            check(orbits(n, [(0, a, n - a), (0, b, n - b)], stats) == gcd(a, b))
            stats["large periodic"] += 1
    print(dict(stats), flush=True)


def resolve(entries):
    pointers = []
    answer = {}
    for length, first, atom in entries:
        if first is None:
            answer[len(pointers)] = atom
            pointers.append(None)
        else:
            pointers.extend(range(first, first + length))
    for i in range(len(pointers)):
        seen = set()
        k = i
        while k not in answer:
            if k in seen:
                return None
            seen.add(k)
            k = pointers[k]
        answer[i] = answer[k]
    return tuple(answer[i] for i in range(len(pointers)))


def copy_checks(rng, stats):
    def test(entries, all_pairs=True):
        expected = resolve(entries)
        try:
            scheme = Copies(entries, stats)
        except ValueError:
            check(expected is None, entries)
            stats["cyclic rejected"] += 1
            return
        check(expected is not None, entries)
        stats["valid schemes"] += 1
        n = len(expected)
        check(tuple(scheme.letter(i) for i in range(n)) == expected)
        r = Rope()
        w = scheme.grammar(r)
        check(r.length[w] == n and tuple(r.letter(w, j) for j in range(n)) == expected)
        if not all_pairs:
            return
        for i, j in combinations(range(n + 1), 2):
            a = scheme.locate(i, j - i, direct=False)
            b = scheme.locate(i, j - i)
            check(
                a == b and expected[a : a + j - i] == expected[i:j],
                (entries, i, j, a, b),
            )
            stats["block queries"] += 1

    for n in range(1, 6):
        for values in product(range(-1, n), repeat=n):
            entries = [
                (1, None, j) if p < 0 else (1, p, None) for j, p in enumerate(values)
            ]
            test(entries, False)
    for _ in range(400):
        n = rng.randint(1, 17)
        i = 0
        pieces = []
        while i < n:
            if rng.randrange(3) == 0:
                pieces.append((1, None, rng.randrange(5)))
                i += 1
            else:
                k = rng.randint(1, n - i)
                pieces.append((k, rng.randint(0, n - k), None))
                i += k
        test(pieces)
    print(dict(stats), flush=True)


def huge_checks(stats):
    # In a rotation by k on an n-cycle, stop at n-1 instead of
    # returning to the first point. The resulting orbit is one path.
    for r in (31, 47, 83):
        n = (1 << r) - 1
        k = n // 3 + 7
        while gcd(n, k) != 1:
            k += 1
        data = [(n - k, k, None), (k - 1, 0, None), (1, None, 42)]
        scheme = Copies(data, stats)
        check(scheme.locate(0) == n - 1)
        first = min((n - k - 1, n - 2), key=lambda x: x * pow(k, -1, n) % n)
        check(scheme.locate(0, 2) == first)
        for i in (0, n // 7, n // 2, n - 1):
            check(scheme.letter(i) == 42)
        stats["large nonlocal"] += 1
    print(dict(stats), flush=True)


if __name__ == "__main__":
    rng = Random(55)
    stats = Counter()
    orbit_checks(rng, stats)
    copy_checks(rng, stats)
    huge_checks(stats)
    print("PASS")
