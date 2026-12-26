"""Direct replay of the signed-cube interpolation construction.

In finite examples we can enumerate every assignment and verify the chosen
subcubes, the mixed differences and the fractional cover after projections.
No large constant from the theorem is needed to accept an example.
"""
from collections import Counter
from itertools import product
from math import prod
import json
from intervals import bits, require, subs


def inversion(f, y, free):
    return sum((-1)**v.bit_count()*f(y | v) for v in subs(free))


def charges(word, price):
    return prod(price[i] for i in bits(word))


def certificate(n, colors, atoms, positive, task, prices):
    U = (1 << n)-1
    data = dict(colors=len(colors), n=n, terms=len(atoms))
    require(sum(colors) == U and all(not a & b for i, a in enumerate(colors)
                                     for b in colors[:i]))
    def hit(z):
        return any(p & z == p for p in positive)
    def g(z):
        return sum(w for p, q, w in atoms if p & z == p and not q & z)

    require(all(not p & q and w for p, q, w in atoms))
    domain = list(subs(U))
    require(all(not hit(x) or not g(x) for x in domain))
    m = sum(charges(p | q, prices) for p, q, _ in atoms)
    data["charge"] = m
    require(all(p & ~x == 0 and all(g(p | s) != 0 for s in subs(x ^ p))
                for x, p in task.items()))
    events = Counter()
    peaks = {}
    for c in colors:
        free = U ^ c
        for x in subs(free):
            if not g(x) or any(g(x | b) for b in subs(free ^ x) if b):
                continue
            z = free ^ x
            coeff = inversion(g, x, z)
            require(coeff == g(x))
            candidates = []
            for i, (p, q, w) in enumerate(atoms):
                def cube(y):
                    return w if p & y == p and not q & y else 0
                v = inversion(cube, x, z)
                if v:
                    require(not (p & c or q & x or z & ~(p | q)))
                    require(free & ~(q | (p & z)) == x)
                    candidates.append((i, v))
            require(candidates and sum(v for _, v in candidates) == coeff)
            require(charges(z, prices) <= m)
            events["peaks"] += 1
            events["summands"] += len(candidates)
            events["cancellation"] += int(any(v*coeff < 0 for _, v in candidates))
            peaks.setdefault(c, []).append(x)
    cover = set()
    for x, p in task.items():
        good = [c for c in colors if not p & c]
        require(len(good) > max(h.bit_count() for h in positive))
        lists = [[y for y in peaks[c] if not x & ~c & ~y] for c in good]
        require(all(lists))
        for selection in product(*lists):
            word = sum(i for i in bits(U) if sum(not y & i for y in selection) <= 1)
            require(not hit(word) and not x & ~word)
            missing = 0
            for c, y in zip(good, selection):
                missing |= U & ~(y | c)
            require(not U & ~(word | missing))
            require(charges(U ^ word, prices) <= m**len(good))
            cover.add(word)
            events["decodings"] += 1
    require(all(any(not x & ~y for y in cover) for x in task))
    data.update(targets=len(task), covered_by=len(cover), **events)
    return data


def blocks(d, k):
    n = d*k
    U = (1 << n)-1
    edges = [((1 << k)-1) << (j*k) for j in range(d)]
    prices = {v: 1+(v.bit_length() % 3) for v in bits(U)}
    atoms = [(sum(edges[j] for j in range(d) if mask >> j & 1),
              0, (-1)**mask.bit_count()) for mask in range(1 << d)]
    masks = [U ^ sum(z) for z in product(*(bits(e) for e in edges))]
    colors = [sum(1 << i for i in range(j, n, k+1)) for j in range(k+1)]
    result = certificate(n, colors, atoms, edges, dict.fromkeys(masks, 0), prices)
    require(result["targets"] == result["covered_by"] == k**d)
    return result


def signed():
    # g is the indicator of exactly one of the first five bits. Its
    # monomials cancel on all higher levels, and it is zero at the origin.
    # Include the last bit freely. Split two terms on that bit.
    n = 6
    terms = []
    for m in range(1, 32):
        w = (-1)**(m.bit_count()-1)*m.bit_count()
        if m in (1, 6):
            terms.extend(((m, 32, w), (m | 32, 0, w)))
        else:
            terms.append((m, 0, w))
    # Add the identically zero identity 1 = (1-x_6)+x_6.
    # This makes cancellations at a surviving extreme point testable.
    v = 30
    terms.extend(((0, v, 1), (32, v, -1), (0, v | 32, -1)))
    prices = {i: i.bit_length() for i in bits(63)}
    result = certificate(n, (1, 2, 4, 8, 16, 32), terms,
                         [e for e in range(32) if e.bit_count() == 2],
                         {x | j: x for x in bits(31) for j in [0, 32]}, prices)
    require(result["cancellation"] > 0)
    return result


if __name__ == "__main__":
    print(json.dumps(dict(blocks=[blocks(2, 3), blocks(3, 3), blocks(4, 2)],
                          signed=signed()), sort_keys=True, indent=2))
