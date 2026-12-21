"""Exact tree synthesis via witness-dependent swaps.

Use labels=(True,) or (False,) to charge only one kind of leaf.
Use both labels for the common-order bound. No coefficient, width or
order is given. The natural coordinate order resolves ties.
"""
from collections import Counter
from compare import bits, check


def peel(universe, penalties):
    remaining = universe
    order = []
    worst = 0
    while remaining:
        values = {j: 0 for j in bits(remaining)}
        for c, j, bad in penalties:
            if c & ~remaining == 0:
                values[j] = max(values[j], (bad & remaining).bit_count())
        d, j = min((v, j) for j, v in values.items())
        worst = max(worst, d)
        order.append(j)
        remaining ^= j
    return order[::-1], worst


def ordered(n, oracle, labels=(False, True)):
    """Return a tree of triples and Boolean leaves, plus run counts."""
    check(n >= 0 and labels and all(type(b) is bool for b in labels))
    universe = (1 << n)-1
    penalties = {}
    terms = set()
    log = Counter()

    def ask(x):
        log["calls"] += 1
        return bool(oracle(x))

    def yes(b, c):
        return ask(c if b else universe ^ c) == b

    def add(b, c):
        terms.add((b, c))
        for j in bits(c):
            penalties[b, c, j] = sum(i for i in bits(universe ^ c)
                                     if not yes(b, (c ^ j) | i))

    while True:
        order, d = peel(universe, [(c, j, bad) for (_, c, j), bad in penalties.items()])
        log["defect"] = max(log["defect"], d)
        log["passes"] += 1
        stack, out, keys = [(0, 0, 0, 0)], [], set()
        while stack:
            combine, level, ones, zeros = stack.pop()
            if combine:
                right = out.pop()
                out.append((combine.bit_length()-1, out.pop(), right))
                continue
            y = ask(ones)
            top = ask(universe ^ zeros)
            if y == top:
                if y in labels and level:
                    x = ones if y else zeros
                    c = x
                    for i in bits(x):
                        if yes(y, c ^ i):
                            c ^= i
                    j = order[level-1]
                    check(c & j)
                    if (y, c) not in terms:
                        add(y, c)
                        break
                    extra = x ^ c
                    check(extra & ~penalties[y, c, j] == 0 and extra.bit_count() <= d)
                    key = y, c, extra
                    check(key not in keys)
                    keys.add(key)
                out.append(y)
                continue
            check(not y and top)
            j = order[level]
            stack.extend(((j, 0, 0, 0), (0, level+1, ones | j, zeros),
                          (0, level+1, ones, zeros | j)))
        else:
            check(len(out) == 1)
            log["witnesses"] = len(terms)
            log["decoded"] = len(keys)
            return out[0], dict(log)
