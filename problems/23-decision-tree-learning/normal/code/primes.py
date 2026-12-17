"""Recover every prime certificate of width at most w.

Only n, a real-degree bound, w and a membership oracle are required.
QUERY responses are collected by the deterministic learner from the
width paper. No oracle calls are made during the certificate search.
Each output (mask, bits) is a conjunction; it is placed under its label.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "quadratic" / "code"))
from nonadaptive import binary, bits, query_plan, restrict, spectrum


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub-1) & mask


def translate(poly, x):
    """The support of f(x XOR y) as a binary polynomial in y."""
    shifted = set()
    for m in poly:
        for a in subsets(m & x):
            shifted.symmetric_difference_update((m ^ a,))
    return frozenset(shifted)


def primes_at(poly, x, w):
    shifted = translate(poly, x)
    b = int(0 in shifted)
    edges = tuple(sorted(shifted - {0}, key=lambda e: (e.bit_count(), e)))
    seen = set()
    work = [0]
    while work:
        s = work.pop()
        if s in seen:
            continue
        seen.add(s)
        missed = next((e for e in edges if not e & s), None)
        if missed is None:
            # Each pin must be the only hit of some edge.
            if all(any((s & e) == 1 << j for e in edges) for j in bits(s)):
                yield b, s, s & x
        elif s.bit_count() < w:
            work.extend(s | (1 << j) for j in bits(missed))


def maximal(poly, w):
    """At most twice the degree many children, regardless of dimension."""
    out = [set(), set()]
    seen = set()
    work = [(poly, 0, 0)]
    while work:
        part, mask, word = work.pop()
        if (mask, word) in seen:
            continue
        seen.add((mask, word))
        if not any(part):
            # Boolean constancy on every point of the current subcube.
            if all(any(restrict_all(poly, mask ^ (1 << j), word))
                   for j in bits(mask)):
                out[int(0 in part)].add((mask, word))
        elif mask.bit_count() < w:
            m = max(part, key=lambda s: (s.bit_count(), -s))
            for i in bits(m):
                for v in (0, 1):
                    work.append((restrict(part, 1 << i, v), mask | (1 << i), word | (v << i)))
    return tuple(map(frozenset, out))


def restrict_all(poly, mask, word):
    for i in bits(mask):
        poly = restrict(poly, 1 << i, word >> i & 1)
    return poly


def learn(n, degree, w, query):
    """Both signs. With the promise C_b <= w, the b list is exact."""
    if min(n, degree, w) < 0:
        raise ValueError("negative bound")
    poly = binary(spectrum(n, min(n, degree), query))
    return maximal(poly, min(n, w))


def by_anchors(n, degree, w, query):
    """Independent search through minimal transversals at fixed inputs."""
    if min(n, degree, w) < 0:
        raise ValueError("negative bound")
    w, degree = min(n, w), min(n, degree)
    poly = binary(spectrum(n, degree, query))
    primes = [set(), set()]
    # This SECOND plan merely supplies anchor points. We do not query it.
    for x in query_plan(n, w)[-1]:
        for b, s, v in primes_at(poly, x, w):
            primes[b].add((s, v))
    return tuple(map(frozenset, primes))


def brute(n, f):
    """All maximal monochromatic subcubes, by truth-table containment."""
    monochrome = [set(), set()]
    for s in range(1 << n):
        for v in subsets(s):
            vals = {f(v | a) for a in subsets(((1 << n)-1) ^ s)}
            if len(vals) == 1:
                monochrome[vals.pop()].add((s, v))
    return tuple(frozenset((s, v) for s, v in cls
                           if all((s ^ (1 << j), v & ~(1 << j)) not in cls for j in bits(s)))
                 for cls in monochrome)


def degree(n, f, mod):
    a = [f(x) for x in range(1 << n)]
    for j in range(n):
        for x in range(1 << n):
            if x >> j & 1:
                a[x] -= a[x ^ (1 << j)]
    return max((i.bit_count() for i, v in enumerate(a)
                if (v % mod if mod else v)), default=0)


def exhaustive():
    checks = primes = sat = 0
    widths = Counter()
    for n in range(4):
        for table in range(1 << (1 << n)):
            def f(x):
                return table >> x & 1

            d, a = degree(n, f, 0), max(1, degree(n, f, 2))
            gold = brute(n, f)
            for w in range(n+1):
                asked = []

                def query(x):
                    asked.append(x)
                    return f(x)

                out = learn(n, d, w, query)
                check(asked == list(query_plan(n, d)[-1]), "query transcript")
                check(by_anchors(n, d, w, f) == out, "two certificate searches")
                for b in (0, 1):
                    small = {p for p in gold[b] if p[0].bit_count() <= w}
                    check(out[b] == small, "prime enumeration")
                    if all(any((x & s) == v for s, v in small)
                           for x in range(1 << n) if f(x) == b):
                        sat += 1
                        check(all((f(x) == b) == any((x & s) == v for s, v in out[b])
                                  for x in range(1 << n)), "normal form")
                checks += 1
            charge = sum(Fraction(1, (2*a)**s.bit_count()) for cls in gold for s, _ in cls)
            check(charge <= 1, "global prefix bound")
            for x in range(1 << n):
                cost = sum(Fraction(1, a**s.bit_count()) for s, v in gold[f(x)] if (x & s) == v)
                check(cost <= 1, "local prefix bound")
            primes += sum(map(len, gold))
            widths.update(s.bit_count() for cls in gold for s, _ in cls)
    return dict(instances=checks, prime_count=primes, exact_lists=sat, widths=dict(widths))

def address():
    """Selector of one row OR; verify the product family of prime patterns."""
    data = []
    for w, length in ((2, 3), (3, 3), (4, 5), (8, 4)):
        q = (w-1).bit_length()
        # Redundant addresses return the first row.
        def f(x):
            row = x & ((1 << q)-1)
            if row >= w:
                row = 0
            return int(bool((x >> (q+row*length)) & ((1 << length)-1)))

        count = 0
        generated = set()
        if w <= 3:
            n = q+w*length
            generated = learn(n, length+q, w, f)[1]
        for choices in product(range(length), repeat=w):
            picked = sum(1 << (q+i*length+j) for i, j in enumerate(choices))
            if w <= 3:
                check((picked, picked) in generated, "address prime missing")
            for i in range(w):
                check(f(picked | i) and not f((picked ^ (1 << (q+i*length+choices[i]))) | i),
                      "inessential literal")
            count += 1
        check(count == length**w, "missing product choices")
        data.append(dict(rows=w, row_width=length, degree_bound=length+q, product=count))
    return data


if __name__ == "__main__":
    result = dict(exhaustive=exhaustive(), addresses=address())
    name = Path(__file__).with_suffix(".json")
    data = json.dumps(result, sort_keys=True, indent=2)+"\n"
    if sys.argv[1:] == ["--write"]:
        name.write_text(data)
    check(data == name.read_text(), "stale prime certificate")
    print(result)
