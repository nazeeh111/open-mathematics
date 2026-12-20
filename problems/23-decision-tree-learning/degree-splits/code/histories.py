"""Finite checks for sparse word construction and adaptive disclosures.

No invocation with Python optimization is permitted because checks use
assertions. Run python3 -B histories.py and compare with histories.json.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb
import json


def restricted_words(w, free):
    for pattern in product((-1, 0, 1), repeat=w):
        if pattern.count(-1) < free:
            continue
        yield frozenset(x for x in range(1 << w)
                        if all(b < 0 or ((x >> j) & 1) == b
                               for j, b in enumerate(pattern)))


def sparse(w, free, p):
    """Fix truth entries using exact binomial tails."""
    cells = list(restricted_words(w, free))

    @lru_cache(None)
    def tail(n, unresolved, hits):
        return sum(comb(unresolved, j)*p**j*(1-p)**(unresolved-j)
                   for j in range(unresolved+1)
                   if not p*n/2 <= hits+j <= 2*p*n)

    def total(assigned):
        return sum(tail(len(c), len(c.difference(assigned)),
                        sum(assigned[x] for x in c.intersection(assigned)))
                   for c in cells)

    assigned = {}
    expectation = initial = total(assigned)
    if not initial < 1:
        raise ValueError("increase the minimum number of free positions")
    for x in range(1 << w):
        a, b = [total({**assigned, x: bit}) for bit in (0, 1)]
        assert (1-p)*a + p*b == expectation
        assigned[x] = int(b < a)
        expectation = min(a, b)
    assert expectation == 0
    for c in cells:
        count = sum(assigned[i] for i in c)
        assert p*len(c)/2 <= count <= 2*p*len(c)
    return {"table": "".join(map(str, assigned.values())), "subcubes": len(cells),
            "initial_expectation": str(initial)}


def stopped(bits, reverse):
    """Two copies, two stages, two free bits per address.

    Slots 0..7 are data. Slots 8..15 store (stage, copy) address pairs.
    The raw query order adapts to answers, including address answers.
    The analysis only, never the tree, reveals all four bits of stage
    i at the first time both copies have hit its actual data family.
    Several stages may cross together. A history is recorded BEFORE
    the next disclosure.
    """
    def value(i):
        return bits >> i & 1

    pinned = {}
    reveals = []
    families = [set(range(h*4, h*4+4)) for h in range(2)]
    stage = 0
    for t in range(17):
        while stage < 2 and all(s.intersection(pinned) for s in families):
            rows = tuple(min(s.intersection(pinned)) for s in families)
            key = (tuple(pinned.items()), tuple(reveals), rows)
            indices = range(8+4*stage, 12+4*stage)
            controls = tuple(value(i) for i in indices)
            yield stage, key, controls
            reveals.append((t, controls))
            for h, s in enumerate(families):
                child = controls[2*h] ^ controls[2*h+1]
                half = len(s)//2
                families[h] = set(sorted(s)[child*half:(child+1)*half])
            stage += 1
        if stage == 2:
            return
        remaining = [j for j in range(16) if j not in pinned]
        assert remaining
        # No change to this policy may use previous extra disclosures.
        j = remaining[(reverse + 5*t + 3*sum(pinned.values())) % len(remaining)]
        pinned[j] = value(j)
        if t == 2 and sum(pinned.values()) == 0:
            return


def check_histories():
    counts = (defaultdict(Counter), defaultdict(Counter))
    tied = incomplete = 0
    for x in range(1 << 16):
        events = list(stopped(x, 1))
        incomplete += len(events) < 2
        if len(events) == 2:
            tied += len(events[0][1][0]) == len(events[1][1][0])
        for stage, key, controls in events:
            counts[stage][key][controls] += 1
    joint = 0
    for stage, histories in enumerate(counts):
        for (prefix, _, _), law in histories.items():
            pins = dict(prefix)
            words = [[pins[i]] if i in pins else [0, 1]
                     for i in range(8+4*stage, 12+4*stage)]
            assert set(law) == set(product(*words))
            assert len(set(law.values())) == 1
            no_reveal = all(len(words[i])*len(words[i+1]) >= 2 for i in (0, 2))
            if no_reveal:
                addresses = Counter()
                for (a, b, c, d), n in law.items():
                    addresses[a ^ b, c ^ d] += n
                assert len(addresses) == 4 and len(set(addresses.values())) == 1
                joint += 1
    assert tied > 0 and incomplete > 0 and joint > 0
    return {"inputs": 1 << 16, "simultaneous": tied, "not_both": incomplete,
            "distinct_histories": list(map(len, counts)), "both_uniform": joint}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    print(json.dumps({"trigger": sparse(5, 4, Fraction(1, 4)),
                      "conditional": check_histories()}, indent=2, sort_keys=True))
