"""Exact probes for the common phase and the entropy argument.

The conditioning, rank, boundary-price and four-table tests adapt
examples from the independent review of Sections 13 and 14. The last
example is an abstract array with 88 balances, not a proposed code.
"""

import json
from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial, lcm, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")


def actual():
    plan = json.loads(
        (Path(__file__).resolve().parents[1] / "matching/biased-plan.json").read_bytes()
    )
    assert plan["left"][324] == [7, 55] and plan["order"][324] == [2]
    assert plan["tags"][236] == [87]
    menus = plan["policies"]
    assert [a[1:] for a in menus[55]] == [[-1, -32], [-1, 15]]
    assert plan["split"][32 - 19] == 15
    assert menus[87][0][1:] == [0, 6, 8, 40]
    m = 10**42
    joint = [[F(0) for _ in menus[87]] for _ in menus[55]]
    for mass, vectors in plan["phases"]:
        assert len(vectors) == 48
        v = iter(vectors)
        counts = [next(v) if len(q) > 1 else [m] for q in menus]
        assert not list(v)
        for q, h in zip(menus, counts, strict=True):
            assert len(q) == len(h) and min(h) >= 0 and sum(h) == m
        for i, a in enumerate(counts[55]):
            for j, b in enumerate(counts[87]):
                joint[i][j] += F(mass * a * b, 10**15 * m**2)
    assert sum(map(sum, joint)) == 1
    offer = sum(joint[0])
    request = sum(row[0] for row in joint)
    assert offer == F(489644815077590, 10**15)
    assert request == (1 - offer) * F(198761632050188, 10**15)
    assert joint[0][0] == 0 < offer * request
    print("PASS rows 324 and 236, product of marginals would count an impossible pair")


def lift():
    # The first and third proposals leave an address unused. The
    # middle one prescribes that instruction as well as the phase.
    prior = [F(1, 3), F(1, 6), F(1, 8), F(3, 8)]
    compatible = [(0, 1), (0,), (2, 3)]
    freq = [F(1, 4), F(1, 2), F(1, 4)]
    weight = [2, 3, 4]
    pi = [sum(prior[a] for a in group) for group in compatible]
    assert pi == [F(1, 2), F(1, 3), F(1, 2)]
    law = {
        (a, z): freq[z] * prior[a] / pi[z]
        for z, group in enumerate(compatible)
        for a in group
    }
    assert [sum(law[a, z] for a in g) for z, g in enumerate(compatible)] == freq
    marginal = [sum(m for (a, _), m in law.items() if a == k) for k in range(4)]
    assert marginal == [F(2, 3), F(1, 12), F(1, 16), F(3, 16)]
    scale = lcm(*(m.denominator for m in [*law.values(), *freq, *marginal]))

    # Compare products after exponentiating the logarithms at a common scale.
    def exponential(terms):
        result = F(1)
        for mass, value in terms:
            exponent = mass * scale
            assert exponent.denominator == 1 and value > 0
            result *= value ** int(exponent)
        return result

    before = exponential((f, pi[z] * weight[z] / f) for z, f in enumerate(freq))
    after = exponential((m, marginal[a] * weight[z] / m) for (a, z), m in law.items())
    correction = exponential((m, m / prior[a]) for a, m in enumerate(marginal))
    assert after == before * correction > before
    print("PASS lift with unused addresses and strictly positive relative entropy")


def matching():
    # Signatures empty, P, PQ, QP. The three first ranks have counts
    # P,P,Q. The next two groups require Q,P. The last two are spares.
    def good(p):
        return sorted(p[:3]) == ["P", "P", "Q"] and p[3:] == ("Q", "P", "*", "*")

    count = sum(good(p) for p in permutations("PQP*Q*P"))
    assert count == 72
    assert F(count, factorial(7)) == F(comb(3, 2), comb(7, 2) * comb(5, 3)) == F(1, 70)
    assert comb(4, 1) * comb(2, 1) * comb(3, 2) == factorial(4)
    assert F(comb(0, 0), comb(2, 2) * comb(0, 0)) == 1
    print("PASS 72 of 5040 permutations, cancellation, and an empty pool")


def prices():
    # Balanced P of weight 2, demand-only Q of weight 3. Only the
    # first is feasible under balance. Both open-domain limits matter.
    for n in range(2, 101):
        theta = 1 - F(1, n)
        x = F(1, n * n)
        assert 2 * theta < 2 * theta + 3 * x < 2
    # Demand and supply of P have weights 3 and 12, respectively.
    # Fix theta_P=1/4. Balance forces equal probabilities.
    for j in range(1, 81):
        x = F(j, 40)
        assert 3 * x + 3 / x - 6 == 3 * (x - 1) ** 2 / x >= 0
    assert (2 * 3) * (2 * 12 * F(1, 4)) == 6**2
    print("PASS limits in the dual and an interior minimizing price")


def support():
    # Imbalances e_0, e_i-e_(i-1) (1 <= i <= 87), -e_87.
    # A duplicate of the first column also issues and demands type 1.
    # All 89 original columns must receive equal total mass. A split of
    # the first column gives 90 active tables and preserves all balances.
    # There is one class of weight 2 at each table.
    edges = [
        ([], [0]),
        *[([i - 1], [i]) for i in range(1, 88)],
        ([87], []),
        ([1], [0, 1]),
    ]

    def score(split):
        counts = [2 - split, *([2] * 88), split]
        assert len(edges) == len(counts) and sum(counts) == 178
        supply, demand = [0] * 88, [0] * 88
        for count, (u, v) in zip(counts, edges, strict=True):
            for s in u:
                supply[s] += count
            for s in v:
                demand[s] += count
        assert supply == demand == [2, 2 + split, *([2] * 86)]
        role = prod(F(b, b + supply[i ^ 1]) ** b for i, b in enumerate(supply))
        return sum(m > 0 for m in counts), 2**178 * role

    (a, x), (b, y), (c, z) = map(score, range(3))
    assert (a, b, c) == (89, 90, 89)
    assert y * y <= x * z and x > y > z
    print("PASS a rational support reduction from 90 to 89 with all 88 balances")


if __name__ == "__main__":
    actual()
    lift()
    matching()
    prices()
    support()
