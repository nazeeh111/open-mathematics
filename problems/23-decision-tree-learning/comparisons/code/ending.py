"""Optimize a common prefix order by minimizing its largest level of leaves.

Only membership queries to an increasing target. The expensive-terminal
examples in the audit do not share their tables with this algorithm.
"""
from collections import Counter
from compare import bits, check


def level(yes, terms, remaining, j, cap):
    """Enumerate the union with a strict cap. Values above cap are truncated."""
    found = set()
    for b, c in sorted(terms):
        if not (j & c) or c & ~remaining:
            continue
        todo = [(c, remaining ^ c)]
        while todo:
            x, candidates = todo.pop()
            if yes(b, x ^ j):
                continue
            found.add((b, x))
            if len(found) > cap:
                return found
            for bit in bits(candidates):
                # Each subset is reached once per certificate by increasing insertions.
                todo.append((x | bit, candidates & -(2*bit)))
    return found


def reverse_search(universe, terms, yes):
    """Each trial uses its own current list and its own optimal order."""
    left = universe
    removed = []
    bottleneck = 0
    witness = None
    while left:
        cap = 1
        while True:
            buckets = {j: level(yes, terms, left, j, cap) for j in bits(left)}
            score, j = min((len(v), i) for i, v in buckets.items())
            if score <= cap:
                break
            cap *= 2
        if score > bottleneck:
            bottleneck = score
            witness = left, {i: sorted(v)[:score] for i, v in buckets.items()}
        removed.append(j)
        left ^= j
    return removed[::-1], bottleneck, witness


def learner(n, oracle, labels=(False, True)):
    """Return tree, optimal order, optimum, lower-bound certificate, statistics."""
    check(n >= 0 and labels and all(type(b) is bool for b in labels))
    universe = (1 << n)-1
    log, terms, cache = Counter(), set(), {}

    def ask(x):
        if x not in cache:
            check(0 <= x <= universe)
            cache[x] = bool(oracle(x))
            log["calls"] += 1
        return cache[x]

    def yes(b, x):
        return ask(x if b else universe ^ x) == b

    while True:
        log["rounds"] += 1
        order, cap, lower = reverse_search(universe, terms, yes)
        stack = [(0, 0, 0, 0)]
        finished, counts = [], Counter()
        while stack:
            parent, k, lo, off = stack.pop()
            if parent:
                r = finished.pop()
                finished.append((parent.bit_length()-1, finished.pop(), r))
                continue
            b = ask(lo)
            upper = ask(universe ^ off)
            if b != upper:
                check(not b and upper)
                j = order[k]
                stack.extend(((j, 0, 0, 0), (0, k+1, lo | j, off),
                              (0, k+1, lo, off | j)))
                continue
            if k and b in labels:
                x = lo if b else off
                if not any(u == b and not c & ~x for u, c in terms):
                    for bit in bits(x):
                        if yes(b, x ^ bit):
                            x ^= bit
                    check((b, x) not in terms)
                    terms.add((b, x))
                    break
                counts[k] += 1
                check(counts[k] <= cap)
            finished.append(b)
        else:
            check(len(finished) == 1 and cap == max(counts.values(), default=0))
            log["terms"] = len(terms)
            log["charged"] = sum(counts.values())
            return finished[0], order, cap, lower, dict(log)


def verify_lower(n, oracle, value, proof, labels=(False, True)):
    """Check a bound on every permutation using just the paired pivotal endpoints."""
    if value == 0:
        return
    v, witnesses = proof
    mask = (1 << n)-1
    check(0 < v <= mask and set(witnesses) == set(bits(v)))
    for j, pairs in witnesses.items():
        check(len(pairs) == value and len(set(pairs)) == value)
        for b, x in pairs:
            check(b in labels and x & j and not x & ~v)
            raw = x if b else mask ^ x
            check(bool(oracle(raw)) == b and bool(oracle(raw ^ j)) != b)
